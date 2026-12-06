/** Main the AC-5 filed lists were measured on. */
export const FILED_ON = "0d38072ec7fddbf383255e757631328171f1e37d";

/** Exact filed list: every failure is listed, and every listed row failed. */
export function filedGap(failed: readonly string[], listed: readonly string[]): { unlisted: string[]; stale: string[] } {
  const have = new Set(listed);
  const saw = new Set(failed);
  return {
    unlisted: failed.filter((id) => !have.has(id)),
    stale: listed.filter((id) => !saw.has(id)),
  };
}
