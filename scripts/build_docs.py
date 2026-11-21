"""Generate a static module reference from the current checkout and its Lean indexes."""

import json
import os
import subprocess
from collections import defaultdict
from html import escape
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / ".lake" / "build" / "doc"
INDEXES = ROOT / ".lake" / "build" / "lib" / "lean"


def page(path, title, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        '<!doctype html><html lang="en"><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1">'
        f'<title>{escape(title)}</title><style>'
        'body{max-width:78rem;margin:2rem auto;padding:0 1rem;font:1rem/1.5 system-ui}'
        'h1,h2,a{overflow-wrap:anywhere}pre{white-space:pre-wrap;overflow-wrap:anywhere;'
        'background:#f5f6f8;padding:1rem}li{margin:.25rem 0}</style>'
        f'<main><h1>{escape(title)}</h1>{body}</main></html>',
        encoding="utf-8",
    )


def link(url, label):
    return f'<a href="{escape(url, quote=True)}">{escape(label)}</a>'


def listing(links):
    return '<ul>' + ''.join(f'<li>{item}</li>' for item in links) + '</ul>'


def main():
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    repo = os.environ.get("GITHUB_REPOSITORY", "optpku/ReasLib")
    groups = defaultdict(list)
    total = 0
    sources = [ROOT / "ReasLib.lean", *sorted((ROOT / "ReasLib").rglob("*.lean"))]
    for source in sources:
        rel = source.relative_to(ROOT)
        module = ".".join(rel.with_suffix("").parts)
        index = json.loads((INDEXES / rel.with_suffix(".ilean")).read_bytes())
        if index["module"] != module:
            raise ValueError(f"Unexpected module in index for {rel}")
        lines = source.read_text(encoding="utf-8").splitlines()
        url = f"https://github.com/{repo}/blob/{commit}/{quote(rel.as_posix())}"
        group = rel.parts[1] if len(rel.parts) > 2 else "Root"
        filename = module + ".html"
        sections = [link("../" + quote(group) + ".html", group), " · ", link(url, "Module source")]
        for name, span in sorted(index["decls"].items(), key=lambda item: item[1]):
            start, _, end, _, *_ = span
            snippet = "\n".join(lines[start:end + 1])
            sections.append(f'<h2>{escape(name)}</h2>' + link(f"{url}#L{start + 1}", "Source")
                            + f'<pre>{escape(snippet)}</pre>')
        page(OUTPUT / "modules" / filename, module, "".join(sections))
        groups[group].append(link("modules/" + quote(filename), module))
        total += len(index["decls"])
    for group, links in groups.items():
        page(OUTPUT / (group + ".html"), group, link("index.html", "ReasLib") + listing(links))
    page(OUTPUT / "index.html", "ReasLib", f"<p>{len(sources):,} modules · {total:,} declarations</p>"
         + listing(link(quote(g) + ".html", g) for g in sorted(groups)))
    print(f"Generated {len(sources):,} module pages with {total:,} declaration entries.")


if __name__ == "__main__":
    main()
