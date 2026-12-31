// Minimal DOM driver for zoo.js navigation tests (used by test_build.py; not part of the site).
// Usage: node dom_harness.js PAGE.html ZOO.js < steps.json
// Steps: {"hash": "#…"} navigates (hashchange), {"key": "Escape"} presses a key,
// {"q": "text"} types into the search box, {"click": "selector"} clicks the first match.
// Prints one JSON summary of the inspector, drawer, search and URL after loading and after each step.
"use strict";
const fs = require("fs");
const VOID = new Set(["br", "input", "img", "meta", "link", "hr"]);
const unesc = (s) => s.replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"')
  .replace(/&#39;/g, "'").replace(/&amp;/g, "&");
class El {
  constructor(tag, attrs = {}) {
    this.tagName = tag; this.attrs = attrs; this.children = []; this.parent = null; this.listeners = {};
    this._text = ""; this.hidden = "hidden" in attrs; this.value = attrs.value || "";
    const self = this;
    this.dataset = new Proxy({}, { get(_, k) { const a = "data-" + String(k).replace(/[A-Z]/g, (c) => "-" + c.toLowerCase()); return self.attrs[a]; },
      set(_, k, v) { self.attrs["data-" + k] = v; return true; } });
    this.classList = {
      _l: () => (self.attrs.class || "").split(/\s+/).filter(Boolean),
      contains(c) { return this._l().includes(c); },
      add(...cs) { const l = this._l(); cs.forEach((c) => { if (!l.includes(c)) l.push(c); }); self.attrs.class = l.join(" "); },
      remove(...cs) { self.attrs.class = this._l().filter((c) => !cs.includes(c)).join(" "); },
      toggle(c, f) { const on = f === undefined ? !this.contains(c) : f; on ? this.add(c) : this.remove(c); return on; },
    };
  }
  get id() { return this.attrs.id; }
  setAttribute(k, v) { this.attrs[k] = String(v); }
  getAttribute(k) { return this.attrs[k]; }
  addEventListener(t, f) { (this.listeners[t] = this.listeners[t] || []).push(f); }
  fire(t, ev = {}) { (this.listeners[t] || []).forEach((f) => f({ target: this, preventDefault(){}, stopPropagation(){}, ...ev })); }
  set textContent(v) { this.children = []; this._text = String(v); }
  get textContent() { return this._text + this.children.map((c) => c.textContent).join(""); }
  set innerHTML(h) { this.children = []; this._text = ""; parseInto(this, h); }
  get innerHTML() { return "[html]"; }
  set onclick(f) { this.listeners.click = [f]; }
  *walk() { for (const c of this.children) { yield c; yield* c.walk(); } }
  matches(sel) { return sel.split(",").some((s) => matchSimple(this, s.trim())); }
  querySelectorAll(sel) { return [...this.walk()].filter((e) => e.matches(sel)); }
  querySelector(sel) { return this.querySelectorAll(sel)[0] || null; }
  closest(sel) { let e = this; while (e) { if (e.matches && e.matches(sel)) return e; e = e.parent; } return null; }
}
function matchOne(el, s) {
  if (!(el instanceof El)) return false;
  const m = s.match(/^([a-z0-9]*)((?:\.[\w-]+)*)((?:\[[^\]]+\])*)((?::not\([^)]*\))*)$/i);
  if (!m) throw new Error("selector " + s);
  if (m[1] && el.tagName !== m[1]) return false;
  for (const c of m[2].split(".").filter(Boolean)) if (!el.classList.contains(c)) return false;
  for (const a of m[3].match(/\[[^\]]+\]/g) || []) {
    const [, k, v] = a.match(/\[([\w-]+)(?:="?([^"\]]*)"?)?\]/);
    if (!(k in el.attrs)) return false;
    if (v !== undefined && el.attrs[k] !== v) return false;
  }
  return true;
}
function matchSimple(el, s) {
  const parts = s.split(/\s*(>)\s*|\s+/).filter(Boolean);
  let i = parts.length - 1; if (!matchOne(el, parts[i])) return false;
  let cur = el; i--;
  while (i >= 0) {
    if (parts[i] === ">") { cur = cur.parent; if (!cur || !matchOne(cur, parts[i - 1])) return false; i -= 2; }
    else { cur = cur.parent; while (cur && !matchOne(cur, parts[i])) cur = cur.parent; if (!cur) return false; i--; }
  }
  return true;
}
function parseInto(root, h) {
  const re = /<!--[\s\S]*?-->|<\/([\w-]+)\s*>|<([\w-]+)((?:\s+[\w:-]+(?:="[^"]*")?)*)\s*(\/?)>|([^<]+)/g;
  let cur = root, m;
  while ((m = re.exec(h))) {
    if (m[1]) { let e = cur; while (e && e.tagName !== m[1]) e = e.parent; if (e && e !== root) cur = e.parent; }
    else if (m[2]) {
      const attrs = {}; (m[3].match(/[\w:-]+(?:="[^"]*")?/g) || []).forEach((a) => { const i = a.indexOf("="); if (i < 0) attrs[a] = ""; else attrs[a.slice(0, i)] = unesc(a.slice(i + 2, -1)); });
      const el = new El(m[2].toLowerCase(), attrs); el.parent = cur; cur.children.push(el);
      if (!m[4] && !VOID.has(el.tagName)) cur = el;
    } else if (m[5] !== undefined) { const t = new El("#text"); t._text = unesc(m[5]); t.parent = cur; cur.children.push(t); }
  }
}

const [pagePath, jsPath] = process.argv.slice(2);
const page = fs.readFileSync(pagePath, "utf8");
const root = new El("#root");
parseInto(root, page.slice(page.indexOf("<main"), page.lastIndexOf("</main>") + 7)
  .replace(/<script id="zoo-data"[\s\S]*?<\/script>/, ""));
const payload = page.match(/<script id="zoo-data" type="application\/json">([\s\S]*?)<\/script>/)[1];
const winL = {}, docL = {};
global.location = { hash: "", pathname: "/", search: "" };
global.history = { replaceState(_a, _b, u) { location.hash = u.startsWith("#") ? u : ""; } };
global.window = { addEventListener(t, f) { winL[t] = f; } };
global.document = {
  getElementById(id) {
    if (id === "zoo-data") return { textContent: payload };
    for (const e of root.walk()) if (e.attrs && e.attrs.id === id) return e;
    return null;
  },
  querySelector: (s) => root.querySelector(s),
  querySelectorAll: (s) => root.querySelectorAll(s),
  addEventListener(t, f) { docL[t] = f; },
};
const steps = JSON.parse(fs.readFileSync(0, "utf8"));
const summary = () => {
  const insp = document.getElementById("insp-uniform");
  const drawer = document.getElementById("zoo-drawer");
  const shown = (sel) => insp.querySelectorAll(sel).filter((b) => !b.hidden);
  return {
    hash: location.hash,
    select: insp.querySelector(".zoo-insp-select").value,
    lists: insp.querySelectorAll(".zoo-insp-cols > section").length,
    picker: shown(".zoo-insp-cls").map((b) => b.attrs["data-x"]),
    selectedCells: insp.querySelectorAll(".zoo-insp-item.cell-selected")
      .map((b) => `${b.attrs["data-a"]}:${b.attrs["data-b"]}`),
    drawerOpen: !!drawer && !drawer.hidden,
    guideLinks: drawer && !drawer.hidden ? drawer.querySelectorAll("a[href]")
      .map((link) => link.getAttribute("href")).filter((href) => href.startsWith("../guide/")) : [],
    faded: root.querySelectorAll(".h-node.q-miss").length,
  };
};
location.hash = steps.length && steps[0].load ? steps.shift().load : "";
eval(fs.readFileSync(jsPath, "utf8"));
const out = [summary()];
for (const st of steps) {
  if (st.hash !== undefined) { location.hash = st.hash; winL.hashchange(); }
  if (st.key) docL.keydown({ key: st.key });
  if (st.q !== undefined) { const s = document.getElementById("zoo-search"); s.value = st.q; s.fire("input"); }
  if (st.click) root.querySelector(st.click).fire("click");
  out.push(summary());
}
process.stdout.write(JSON.stringify(out));
