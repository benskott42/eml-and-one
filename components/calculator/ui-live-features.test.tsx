import assert from "node:assert/strict";
import { JSDOM } from "jsdom";

const boot = new JSDOM("<!doctype html><html><body></body></html>", {
  url: "http://localhost/",
  pretendToBeVisual: true,
});
const bootView = boot.window;
const globals = globalThis as unknown as {
  window: typeof bootView;
  document: Document;
  HTMLElement: typeof bootView.HTMLElement;
  self: typeof bootView;
  navigator: Navigator;
  IS_REACT_ACT_ENVIRONMENT: boolean;
};
globals.window = bootView;
globals.self = bootView;
globals.document = bootView.document;
globals.HTMLElement = bootView.HTMLElement;
globals.IS_REACT_ACT_ENVIRONMENT = true;

function installDom(url: string, clipboardWrite?: (text: string) => Promise<void>) {
  const dom = new JSDOM(`<!doctype html><html><body><div id="root"></div></body></html>`, {
    url,
    pretendToBeVisual: true,
  });
  const view = dom.window;
  globals.window = view;
  globals.self = view;
  globals.document = view.document;
  globals.HTMLElement = view.HTMLElement;
  if (clipboardWrite) {
    Object.defineProperty(view.navigator, "clipboard", {
      configurable: true,
      value: { writeText: clipboardWrite },
    });
  }
  Object.defineProperty(globalThis, "navigator", {
    configurable: true,
    value: view.navigator,
  });
  const mount = view.document.getElementById("root");
  assert.ok(mount, "missing #root mount element");
  return { dom, view, mount };
}

async function waitFor(
  act: (cb: () => Promise<void> | void) => Promise<void>,
  predicate: () => boolean,
  label: string,
  maxSteps = 120,
) {
  for (let i = 0; i < maxSteps; i += 1) {
    if (predicate()) return;
    await act(async () => {
      await new Promise((resolve) => setTimeout(resolve, 25));
    });
  }
  assert.ok(predicate(), `timed out waiting for: ${label}`);
}

async function main() {
  const { act } = await import("react");
  const { createRoot } = await import("react-dom/client");
  const { renderToStaticMarkup } = await import("react-dom/server");
  const { EmlCalculator } = await import("../EmlCalculator");
  const { BallCertPanel } = await import("./BallCertPanel");
  const { buildShareUrl, parseShareParams } = await import("./shareUrl");
  const { compileExpression } = await import("../../lib/eml/parse");

  // 1. Pure shareUrl round-trip & edge-case tests
  {
    const cleanUrl = buildShareUrl("https://example.com/eml-and-one/", {
      expr: "sin(pi/6)",
      xText: "0.5",
      yText: "2",
      zText: "3",
      mode: "exact",
      engine: "ball",
      inspectorOpen: false,
      ballOpen: false,
      ballPrecision: 120,
      ladderOpen: false,
    });
    assert.equal(cleanUrl, "https://example.com/eml-and-one/?expr=sin%28pi%2F6%29");

    const fullUrl = buildShareUrl("https://example.com/eml-and-one/?old=keep", {
      expr: "ln(x+1)",
      xText: "4",
      yText: "2",
      zText: "3",
      mode: "float",
      engine: "point",
      inspectorOpen: true,
      ballOpen: true,
      ballPrecision: 240,
      ladderOpen: true,
    });
    const parsedFull = parseShareParams(new URL(fullUrl).search);
    assert.equal(parsedFull.hasAny, true);
    assert.equal(parsedFull.expr, "ln(x+1)");
    assert.equal(parsedFull.xText, "4");
    assert.equal(parsedFull.yText, null);
    assert.equal(parsedFull.mode, "float");
    assert.equal(parsedFull.engine, "point");
    assert.equal(parsedFull.inspectorOpen, true);
    assert.equal(parsedFull.ballOpen, true);
    assert.equal(parsedFull.ballPrecision, 240);
    assert.equal(parsedFull.ladderOpen, true);

    const parsedInvalid = parseShareParams("?mode=bogus&prec=999&engine=other&expr=%20%20");
    assert.equal(parsedInvalid.hasAny, false);
    assert.equal(parsedInvalid.mode, null);
    assert.equal(parsedInvalid.ballPrecision, null);
    assert.equal(parsedInvalid.engine, null);
    assert.equal(parsedInvalid.expr, null);

    const parsedAutoOpen = parseShareParams("?ladder=1&mode=hardware&prec=480");
    assert.equal(parsedAutoOpen.mode, "float");
    assert.equal(parsedAutoOpen.ladderOpen, true);
    assert.equal(parsedAutoOpen.ballOpen, true);
    assert.equal(parsedAutoOpen.inspectorOpen, true);
    assert.equal(parsedAutoOpen.ballPrecision, 480);
  }

  // 2. SSR static markup check (SSR-safe, Copy link present, no data-ready)
  {
    const html = renderToStaticMarkup(<EmlCalculator />);
    assert.ok(html.includes(">Copy link</button>"), "SSR output must include Copy link button");
    assert.ok(!html.includes("data-ready"), "SSR output must not include data-ready");
  }

  // 3. BallCertPanel Precision Ladder Comparison test
  {
    const { view, mount } = installDom("http://localhost/");
    const root = createRoot(mount);
    const node = compileExpression("ln(2)", {});
    await act(async () => {
      root.render(<BallCertPanel node={node} />);
    });

    const outerDetails = view.document.querySelector("details.ti-ball-cert");
    assert.ok(outerDetails instanceof view.HTMLDetailsElement, "missing BallCertPanel details");
    assert.equal(outerDetails.open, false);

    await act(async () => {
      outerDetails.open = true;
      outerDetails.dispatchEvent(new view.Event("toggle"));
    });

    await waitFor(
      act,
      () => view.document.querySelectorAll(".ti-ball-cand").length > 0,
      "initial 120d ball certificate",
    );

    const ladderDetails = view.document.querySelector("details.ti-ball-ladder");
    assert.ok(ladderDetails instanceof view.HTMLDetailsElement, "missing Precision Ladder details");
    assert.equal(ladderDetails.open, false);

    await act(async () => {
      ladderDetails.open = true;
      ladderDetails.dispatchEvent(new view.Event("toggle"));
    });

    await waitFor(
      act,
      () => {
        const rows = [...view.document.querySelectorAll("table[aria-label='Precision ladder comparison'] tbody tr")];
        return (
          rows.length === 5 &&
          rows.every((row) => !row.textContent?.includes("pending…") && !row.textContent?.includes("—"))
        );
      },
      "precision ladder all 5 rungs evaluated",
    );

    const rows = [...view.document.querySelectorAll("table[aria-label='Precision ladder comparison'] tbody tr")];
    const rungLabels = rows.map((r) => r.querySelector("th button")?.textContent?.trim());
    assert.deepEqual(rungLabels, ["40d", "80d", "120d", "240d", "480d"]);
    assert.ok(rows[0]!.textContent?.includes("bounded"), "40d rung should be bounded");
    assert.ok(rows[4]!.textContent?.includes("47"), "480d rung should certify ~47x digits");

    // Clicking 240d rung switches active precision to 240d
    const btn240 = rows[3]!.querySelector("th button");
    assert.ok(btn240 instanceof view.HTMLButtonElement, "missing 240d button in ladder");
    await act(async () => {
      btn240.click();
    });
    assert.equal(btn240.getAttribute("aria-pressed"), "true");

    await act(async () => {
      root.unmount();
    });
    view.close();
  }

  // 4. URL query-param hydration & Copy link test (expr + mode + x + inspector + ball + prec + ladder)
  {
    const copied: string[] = [];
    const { view, mount } = installDom(
      "http://localhost/?expr=ln(2)&mode=float&x=3&inspector=1&ball=1&prec=240&ladder=1",
      async (text) => {
        copied.push(text);
      },
    );
    const root = createRoot(mount);
    await act(async () => {
      root.render(<EmlCalculator />);
    });

    await waitFor(
      act,
      () => (view.document.querySelector(".ti-lcd-result")?.textContent ?? "").includes("0.693147"),
      "URL hydrated ln(2) result",
    );

    const statusText = view.document.querySelector(".ti-lcd-status")?.textContent ?? "";
    assert.ok(statusText.includes("hardware view"), `expected hardware view status, got: ${statusText}`);

    const xInput = view.document.querySelector(".ti-fields input");
    assert.ok(xInput instanceof view.HTMLInputElement && xInput.value === "3", "x field did not hydrate to 3");

    await waitFor(
      act,
      () => {
        const rows = [...view.document.querySelectorAll("table[aria-label='Precision ladder comparison'] tbody tr")];
        return rows.length === 5 && rows.every((r) => !r.textContent?.includes("pending…"));
      },
      "URL hydrated precision ladder table",
    );

    const copyBtn = [...view.document.querySelectorAll("button")].find(
      (b) => b.textContent?.trim() === "Copy link",
    );
    assert.ok(copyBtn instanceof view.HTMLButtonElement, "missing Copy link button");
    await act(async () => {
      copyBtn.click();
    });

    assert.equal(copied.length, 1, "clipboard.writeText should be called once");
    const shared = new URL(copied[0]!);
    assert.equal(shared.searchParams.get("expr"), "ln(2)");
    assert.equal(shared.searchParams.get("mode"), "float");
    assert.equal(shared.searchParams.get("x"), "3");
    assert.equal(shared.searchParams.get("inspector"), "1");
    assert.equal(shared.searchParams.get("ball"), "1");
    assert.equal(shared.searchParams.get("prec"), "240");
    assert.equal(shared.searchParams.get("ladder"), "1");
    assert.equal(copyBtn.textContent?.trim(), "Copied link");

    // Keyboard shortcuts still work after URL hydration
    await act(async () => {
      view.dispatchEvent(new view.KeyboardEvent("keydown", { key: "1", bubbles: true }));
    });
    assert.equal(view.document.querySelector(".ti-lcd-result")?.textContent?.trim(), "1");

    await act(async () => {
      root.unmount();
    });
    view.close();
  }

  // 5. URL hydration with ?prog=11E and Copy link encoding
  {
    const copied: string[] = [];
    const { view, mount } = installDom("http://localhost/?prog=11E", async (text) => {
      copied.push(text);
    });
    const root = createRoot(mount);
    await act(async () => {
      root.render(<EmlCalculator />);
    });

    await waitFor(
      act,
      () => (view.document.querySelector(".ti-lcd-result")?.textContent ?? "").includes("2.718"),
      "URL hydrated ?prog=11E",
    );

    const copyBtn = [...view.document.querySelectorAll("button")].find(
      (b) => b.textContent?.trim() === "Copy link",
    );
    assert.ok(copyBtn instanceof view.HTMLButtonElement);
    await act(async () => {
      copyBtn.click();
    });
    assert.equal(new URL(copied[0]!).searchParams.get("prog"), "11E");

    await act(async () => {
      root.unmount();
    });
    view.close();
  }

  // 6. Invalid URL expr & missing clipboard must fail gracefully without throwing
  {
    const { view, mount } = installDom("http://localhost/?expr=sin((&mode=bogus&prec=999");
    const root = createRoot(mount);
    await act(async () => {
      root.render(<EmlCalculator />);
    });

    await waitFor(
      act,
      () => (view.document.querySelector(".ti-lcd-error")?.textContent ?? "").length > 0,
      "invalid URL expression error on screen",
    );

    const copyBtn = [...view.document.querySelectorAll("button")].find(
      (b) => b.textContent?.trim() === "Copy link",
    );
    assert.ok(copyBtn instanceof view.HTMLButtonElement);
    await act(async () => {
      copyBtn.click();
    });

    await act(async () => {
      root.unmount();
    });
    view.close();
  }

  // 7. Copy link must reproduce the value on screen, or say that it cannot
  {
    type Page = {
      view: ReturnType<typeof installDom>["view"];
      copied: string[];
      screen: () => string;
      press: (label: string) => Promise<void>;
      type: (label: string, value: string) => Promise<void>;
      compute: (source: string) => Promise<void>;
      copy: () => Promise<URL | null>;
      close: () => Promise<void>;
    };

    const open = async (url: string): Promise<Page> => {
      const copied: string[] = [];
      const { view, mount } = installDom(url, async (text) => {
        copied.push(text);
      });
      const root = createRoot(mount);
      await act(async () => {
        root.render(<EmlCalculator />);
      });
      const settle = async () => {
        await act(async () => {
          await new Promise((resolve) => setTimeout(resolve, 25));
        });
        await waitFor(
          act,
          () => !/comput/i.test(view.document.querySelector(".ti-lcd")?.textContent ?? ""),
          "calculation to finish",
          400,
        );
      };
      const press = async (label: string) => {
        const button = [...view.document.querySelectorAll("button")].find(
          (b) => (b.querySelector(".ti-key-main")?.textContent ?? b.textContent)?.trim() === label,
        ) ?? [...view.document.querySelectorAll("button")].find((b) => b.firstChild?.textContent?.trim() === label);
        assert.ok(button instanceof view.HTMLButtonElement, `missing button ${label}`);
        await act(async () => {
          button.click();
        });
        await settle();
      };
      const type = async (label: string, value: string) => {
        const field = [...view.document.querySelectorAll("label.ti-label")]
          .find((l) => l.textContent?.trim() === label)
          ?.querySelector("input");
        assert.ok(field instanceof view.HTMLInputElement, `missing field ${label}`);
        const setter = Object.getOwnPropertyDescriptor(view.HTMLInputElement.prototype, "value")?.set;
        assert.ok(setter);
        await act(async () => {
          // React reads a native "input" event once its value tracker sees a change.
          const props = Object.entries(field).find(([key]) => key.startsWith("__reactProps"))?.[1] as {
            onChange: (event: { target: { value: string } }) => void;
          };
          setter.call(field, value);
          props.onChange({ target: { value } });
        });
      };
      await settle();
      return {
        view,
        copied,
        screen: () => view.document.querySelector(".ti-lcd-result")?.textContent?.trim() ?? "",
        press,
        type,
        compute: async (source) => {
          await type("Expression, compiled into EML", source);
          await press("Compute");
        },
        copy: async () => {
          const before = copied.length;
          const button = view.document.querySelector("button.ti-copy-link");
          assert.ok(button instanceof view.HTMLButtonElement);
          await act(async () => {
            button.click();
          });
          return copied.length > before ? new URL(copied[copied.length - 1]!) : null;
        },
        close: async () => {
          await act(async () => {
            root.unmount();
          });
          view.close();
        },
      };
    };

    const failures: string[] = [];
    // Runs the steps, copies, and loads the link in a new page: both screens must read the same.
    const reproduces = async (name: string, steps: (page: Page) => Promise<void>, start = "http://localhost/") => {
      try {
        const page = await open(start);
        await steps(page);
        const shown = page.screen();
        const link = await page.copy();
        await page.close();
        assert.ok(link, `nothing was copied for ${shown}`);
        const loaded = await open(link.toString());
        const reloaded = loaded.screen();
        await loaded.close();
        assert.equal(reloaded, shown, `link ${link.search}`);
      } catch (err) {
        failures.push(`${name}: ${err instanceof Error ? err.message : String(err)}`);
      }
    };

    for (const action of ["Undo", "drop", "swap"]) {
      await reproduces(`compute, compute, ${action}`, async (p) => {
        await p.compute("2+3");
        await p.compute("7*7");
        await p.press(action);
        assert.equal(p.screen(), "5");
      });
    }
    await reproduces("compute x+1, then change x", async (p) => {
      await p.type("x", "2");
      await p.compute("x+1");
      await p.type("x", "5");
      assert.equal(p.screen(), "3");
    });
    await reproduces("compute x+1, change x, press exp", async (p) => {
      await p.type("x", "2");
      await p.compute("x+1");
      await p.type("x", "5");
      await p.press("exp");
    });
    await reproduces("compute x+1, change x, push x, add", async (p) => {
      await p.type("x", "2");
      await p.compute("x+1");
      await p.type("x", "5");
      await p.press("push x");
      await p.press("+");
      assert.equal(p.screen(), "8");
    });
    await reproduces("load word x, change x", async (p) => {
      await p.type("Program number (#110) or a word of 1 and E (11E); binary as 0b110", "x1E");
      await p.press("Load");
      await p.type("x", "2");
    });
    await reproduces("load word x, press exp", async (p) => {
      await p.type("Program number (#110) or a word of 1 and E (11E); binary as 0b110", "x1E");
      await p.press("Load");
      await p.press("exp");
    });
    await reproduces("compute sin(1), press sin", async (p) => {
      await p.compute("sin(1)");
      await p.press("sin");
    });
    await reproduces("compute sin(2), press tan", async (p) => {
      await p.compute("sin(2)");
      await p.press("tan");
    });
    await reproduces("clear, 1, sin, sin", async (p) => {
      await p.press("Clear");
      await p.press("1");
      await p.press("sin");
      await p.press("sin");
    });
    // Mode switch and the undo rebuild keep what the link is made from.
    await reproduces("compute x+1, hardware, change x, undo a push", async (p) => {
      await p.type("x", "2");
      await p.compute("x+1");
      await p.press("hardware");
      await p.press("1");
      await p.press("exact");
      await p.press("Undo");
      await p.type("x", "5");
      assert.equal(p.screen(), "3");
    });
    // A key result on a loaded x is linked from the circuit the screen read, not the symbolic one.
    for (const keys of [["±", "1/x"], ["±", "1/x", "exp"]]) {
      await reproduces(`x=0, load x, ${keys.join(", ")}`, async (p) => {
        await p.type("x", "0");
        await p.type("Program number (#110) or a word of 1 and E (11E); binary as 0b110", "x");
        await p.press("Load");
        for (const key of keys) await p.press(key);
      });
    }

    // Old links keep loading and copy back.
    await reproduces("old prog link", async () => {}, "http://localhost/?prog=11E");
    await reproduces("old expr link with x", async () => {}, "http://localhost/?expr=x%2B1&x=2&engine=point");

    // Empty stack: the link carries no calculation.
    try {
      const page = await open("http://localhost/");
      const link = await page.copy();
      assert.equal(page.screen(), "0");
      assert.ok(link, "nothing was copied");
      assert.equal(link.searchParams.get("expr"), null);
      assert.equal(link.searchParams.get("prog"), null);
      await page.close();
    } catch (err) {
      failures.push(`fresh load: ${err instanceof Error ? err.message : String(err)}`);
    }

    // A value with no link: nothing is copied and the screen says so.
    try {
      const page = await open("http://localhost/");
      await page.compute("sin(1)");
      await page.press("sin");
      await page.press("x²");
      const link = await page.copy();
      assert.equal(link, null, `copied ${link?.search}`);
      assert.match(page.view.document.querySelector(".ti-lcd-error")?.textContent ?? "", /No link was copied/);
      // The message goes once a link can be made again.
      await page.press("drop");
      await page.press("1");
      assert.ok(await page.copy(), "nothing was copied");
      assert.equal(page.view.document.querySelector(".ti-lcd-error"), null);
      await page.close();
    } catch (err) {
      failures.push(`unencodable value: ${err instanceof Error ? err.message : String(err)}`);
    }

    assert.deepEqual(failures, [], failures.join("\n"));
  }

  console.log("ui-live-features tests passed");
}

main().catch((err: unknown) => {
  console.error(err);
  process.exit(1);
});
