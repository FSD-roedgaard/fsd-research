const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const [catalog, doc, output] = process.argv.slice(2);
if (!catalog || !doc || !output) throw new Error("Usage: node pdftex-js.cjs TOOLCHAIN SOURCE.tex OUTPUT");
const root = path.dirname(path.resolve(doc));
const messages = [];
const box = {
  self: {
    postMessage(raw) {
      const message = JSON.parse(raw);
      if (message.command === "stdout" || message.command === "stderr") {
        messages.push(message.contents);
      } else if (message.command === "error") {
        messages.push(message.message);
      }
    }
  },
  print() {},
  printErr() {},
  console,
  Date: class BuildDate extends Date {
    constructor(...args) { super(...(args.length ? args : [Date.UTC(2026, 11, process.env.FSD_BUILD_DAY === "21" ? 21 : process.env.FSD_BUILD_DAY === "15" ? 15 : process.env.FSD_BUILD_DAY === "12" ? 12 : 10, 12)])); }
    static now() { return Date.UTC(2026, 11, process.env.FSD_BUILD_DAY === "21" ? 21 : process.env.FSD_BUILD_DAY === "15" ? 15 : process.env.FSD_BUILD_DAY === "12" ? 12 : 10, 12); }
  },
  setTimeout, clearTimeout
};
vm.createContext(box);
vm.runInContext(fs.readFileSync(path.join(catalog, "pdftex-worker.js"), "utf8"), box);
const api = box.g;
function mountDirectory(host, virtual) {
  for (const entry of fs.readdirSync(host, {withFileTypes: true})) {
    const dest = virtual + "/" + entry.name;
    if (entry.isDirectory()) {
      api.oc("/", dest, true, true);
      mountDirectory(path.join(host, entry.name), dest);
    } else if (entry.isFile() && !entry.name.endsWith(".b64")) {
      api.Ma(virtual || "/", entry.name, Array.from(fs.readFileSync(path.join(host, entry.name))), true, false);
    }
  }
}
mountDirectory(path.join(catalog, "texlive"), "");
const base = path.basename(doc);
const job = base.replace(/\.tex$/, "");
for (const name of fs.readdirSync(root)) {
  if (/\.(tex|bbl|bib|sty|cls|aux|toc|out)$/.test(name)) {
    if (!/\.(bbl|aux|toc|out)$/.test(name) || !fs.existsSync(path.join(output,name)))
      api.Ma("/", name, Array.from(fs.readFileSync(path.join(root, name))), true, true);
  }
}
for (const ext of ["aux","toc","out","bbl"]) {
  const file = job + "." + ext;
  if (fs.existsSync(path.join(output,file)))
    api.Ma("/",file,Array.from(fs.readFileSync(path.join(output,file))),true,true);
}
box.self.onmessage({data: JSON.stringify({command:"run", arguments:["-interaction=nonstopmode","-halt-on-error","-output-format","pdf",base]})});
fs.mkdirSync(output,{recursive:true});
for (const ext of ["pdf","log","aux","out","toc"]) {
  const name = job + "." + ext;
  try {fs.writeFileSync(path.join(output,name), Buffer.from(api.readFile("/"+name)))} catch(err) { }
}
const txt = messages.join("\n");
console.log(txt);
process.exitCode = /^!|Fatal error|Emergency stop/m.test(txt) || !/Output written on/.test(txt) ? 1 : 0;
