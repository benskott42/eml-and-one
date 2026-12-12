/**
 * Packing for a share-link program.
 *
 * A link written before this stores the program as plain text (`1`, `E`, `x`, `y`, `z`,
 * a press string, or `#` plus digits). That text does not start with `~`, so it is
 * returned unchanged. A longer program is stored only when a `~1` prefix plus an
 * unpadded base64url payload is shorter than the plain text and within the link budget.
 *
 * The payload is a byte stream, identical in the browser and in Node (no zlib):
 * - `1`–`127`: that many following literal bytes
 * - `128`–`255`: a copy. The length is `tag − 125` (3–130). The next two bytes are a
 *   big-endian distance, `1`–`65535`, counting back from the end of the output.
 * A copy may overlap itself, so a run is a distance of 1. Output longer than
 * `MAX_SHARE_PLAIN` is rejected, so a hostile payload cannot expand without bound.
 */

/**
 * Longest program a link will expand a payload into.
 * `0 − sin(sin(x))` is about 410,000 tokens; anything larger is refused.
 */
export const MAX_SHARE_PLAIN = 524_288;

/**
 * Longest `prog` query value a link will carry, plain or packed.
 * That same word packs to about 50,000 characters.
 */
export const MAX_SHARE_PARAM = 65_536;

const MIN_MATCH = 3;
const MAX_MATCH = 130;
const WINDOW = 65_535;
const CHAIN = 32;
const HASH_BITS = 16;
const HASH_SIZE = 1 << HASH_BITS;
const B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

const b64Value = new Int16Array(128);
b64Value.fill(-1);
for (let i = 0; i < B64.length; i += 1) b64Value[B64.charCodeAt(i)] = i;

function isByteString(text: string): boolean {
  for (let i = 0; i < text.length; i += 1) {
    if (text.charCodeAt(i) > 255) return false;
  }
  return true;
}

function hash3(text: string, i: number): number {
  return ((text.charCodeAt(i) << 10) ^ (text.charCodeAt(i + 1) << 5) ^ text.charCodeAt(i + 2)) & (HASH_SIZE - 1);
}

function packBytes(text: string): Uint8Array {
  const n = text.length;
  const head = new Int32Array(HASH_SIZE);
  head.fill(-1);
  const prev = new Int32Array(n);
  const out: number[] = [];

  const insert = (i: number) => {
    if (i + 2 >= n) return;
    const h = hash3(text, i);
    prev[i] = head[h];
    head[h] = i;
  };

  const find = (i: number): { dist: number; len: number } | null => {
    if (i + MIN_MATCH > n) return null;
    let p = head[hash3(text, i)];
    let chain = 0;
    const minPos = i > WINDOW ? i - WINDOW : 0;
    let bestLen = MIN_MATCH - 1;
    let bestDist = 0;
    while (p >= minPos && chain < CHAIN) {
      chain += 1;
      const max = Math.min(MAX_MATCH, n - i);
      let len = 0;
      while (len < max && text.charCodeAt(p + len) === text.charCodeAt(i + len)) len += 1;
      if (len > bestLen) {
        bestLen = len;
        bestDist = i - p;
        if (len === MAX_MATCH) break;
      }
      const next = prev[p];
      if (next === p) break;
      p = next;
    }
    if (bestLen < MIN_MATCH || bestDist < 1 || bestDist > WINDOW) return null;
    return { dist: bestDist, len: bestLen };
  };

  let i = 0;
  let lit = 0;
  const flush = (end: number) => {
    while (lit < end) {
      const count = Math.min(127, end - lit);
      out.push(count);
      for (let k = 0; k < count; k += 1) out.push(text.charCodeAt(lit + k));
      lit += count;
    }
  };

  while (i < n) {
    const match = find(i);
    if (match) {
      flush(i);
      out.push(128 + (match.len - MIN_MATCH));
      out.push((match.dist >> 8) & 0xff, match.dist & 0xff);
      for (let k = 0; k < match.len; k += 1) insert(i + k);
      i += match.len;
      lit = i;
    } else {
      insert(i);
      i += 1;
    }
  }
  flush(n);
  return Uint8Array.from(out);
}

function toB64Url(bytes: Uint8Array): string {
  let out = "";
  let i = 0;
  while (i + 3 <= bytes.length) {
    const n = (bytes[i] << 16) | (bytes[i + 1] << 8) | bytes[i + 2];
    out += B64[(n >>> 18) & 63] + B64[(n >>> 12) & 63] + B64[(n >>> 6) & 63] + B64[n & 63];
    i += 3;
  }
  const rem = bytes.length - i;
  if (rem === 1) {
    const n = bytes[i] << 16;
    out += B64[(n >>> 18) & 63] + B64[(n >>> 12) & 63];
  } else if (rem === 2) {
    const n = (bytes[i] << 16) | (bytes[i + 1] << 8);
    out += B64[(n >>> 18) & 63] + B64[(n >>> 12) & 63] + B64[(n >>> 6) & 63];
  }
  return out;
}

function fromB64Url(text: string): Uint8Array | null {
  if (text.length % 4 === 1) return null;
  const out = new Uint8Array(Math.floor((text.length * 3) / 4));
  let o = 0;
  let buf = 0;
  let bits = 0;
  for (let i = 0; i < text.length; i += 1) {
    const code = text.charCodeAt(i);
    const v = code < 128 ? b64Value[code] : -1;
    if (v < 0) return null;
    buf = (buf << 6) | v;
    bits += 6;
    if (bits >= 8) {
      bits -= 8;
      out[o] = (buf >>> bits) & 0xff;
      o += 1;
      // Drop bits already emitted. `<<` is 32-bit, so a stale high bit would corrupt the next byte.
      buf &= (1 << bits) - 1;
    }
  }
  if (bits > 0 && buf !== 0) return null;
  if (o !== out.length) return null;
  return out;
}

function codesToString(codes: number[]): string {
  let out = "";
  const chunk = 4096;
  for (let i = 0; i < codes.length; i += chunk) {
    out += String.fromCharCode(...codes.slice(i, i + chunk));
  }
  return out;
}

/** Expand a packed payload. Null when the stream is truncated, inconsistent, or too long. */
function unpackShareBytes(bytes: Uint8Array): string | null {
  if (bytes.length === 0) return "";
  const codes: number[] = [];
  let i = 0;
  while (i < bytes.length) {
    const tag = bytes[i];
    i += 1;
    if (tag === 0) return null;
    if (tag < 128) {
      if (i + tag > bytes.length) return null;
      if (codes.length + tag > MAX_SHARE_PLAIN) return null;
      for (let k = 0; k < tag; k += 1) {
        codes.push(bytes[i]);
        i += 1;
      }
      continue;
    }
    const len = tag - 128 + MIN_MATCH;
    if (i + 2 > bytes.length) return null;
    const dist = (bytes[i] << 8) | bytes[i + 1];
    i += 2;
    if (dist < 1 || dist > codes.length || dist > WINDOW) return null;
    if (codes.length + len > MAX_SHARE_PLAIN) return null;
    const start = codes.length - dist;
    for (let k = 0; k < len; k += 1) {
      const byte = codes[start + k];
      if (byte === undefined) return null;
      codes.push(byte);
    }
  }
  return codesToString(codes);
}

/** The `prog` value for a packed payload, including a hostile one a test builds by hand. */
export function packedParam(bytes: Uint8Array): string {
  return `~1${toB64Url(bytes)}`;
}

/**
 * What `prog` should carry, or null when the program cannot fit.
 * Plain text is kept when it fits and is no longer than the packing.
 */
export function linkProgramParam(prog: string): string | null {
  if (prog.length === 0) return "";
  if (prog.length > MAX_SHARE_PLAIN) return null;

  let packed: string | null = null;
  if (isByteString(prog)) {
    const param = packedParam(packBytes(prog));
    if (param.length <= MAX_SHARE_PARAM && readLinkProgram(param) === prog) packed = param;
  }

  // A raw value that starts with "~" would be read as packing, so it cannot be stored raw.
  const rawOk = prog.length <= MAX_SHARE_PARAM && !prog.startsWith("~");
  if (rawOk && (packed === null || prog.length <= packed.length)) return prog;
  return packed;
}

/**
 * The program a `prog` value names. Plain text (anything that does not start with `~`)
 * is returned as it was stored. A `~1` payload that is truncated, padded, oversized, or
 * not the version this reader knows is null, and this does not throw.
 */
export function readLinkProgram(param: string): string | null {
  if (!param.startsWith("~")) return param;
  if (param.length < 3 || param.charCodeAt(1) !== 49) return null;
  if (param.length > MAX_SHARE_PARAM) return null;
  try {
    const bytes = fromB64Url(param.slice(2));
    if (!bytes || bytes.length === 0) return null;
    const plain = unpackShareBytes(bytes);
    return plain && plain.length > 0 ? plain : null;
  } catch {
    return null;
  }
}
