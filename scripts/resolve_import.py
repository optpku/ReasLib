#!/usr/bin/env python3
"""Look up replacement imports, changed public names or historical declaration locations."""
import argparse
import csv
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PRIOR_REVISION = "497cc8961389bb66ac155f3cb2ffb4d0223bd155"


def rows(table):
    with (ROOT / "docs" / table).open(encoding="utf-8", newline="") as stream:
        yield from csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)


def module_name(value):
    path = Path(value)
    if path.is_absolute():
        try:
            path = path.relative_to(ROOT)
        except ValueError:
            raise argparse.ArgumentTypeError("the path must be inside this checkout") from None
    name = path.as_posix().removesuffix(".lean").replace("/", ".")
    parts = name.split(".")
    if parts[0] not in {"ReasLib", "StacksCore"} or any(not p or p.strip() != p or "\\" in p for p in parts):
        raise argparse.ArgumentTypeError("expected a ReasLib or StacksCore module name or source path")
    return name


def source(name):
    path = Path(*name.split(".")).with_suffix(".lean")
    package = name.split(".")[0]
    if package in {"Mathlib", "Batteries"}:
        return ROOT / ".lake" / "packages" / package.lower() / path
    if package in {"Init", "Lean", "Std"}:
        # Some tags refer to Lean itself. Look up the pinned source without starting Lean.
        elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
        version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        toolchain = version.replace("/", "--").replace(":", "---")
        prefix = Path(os.environ.get("LEAN_SYSROOT", elan / "toolchains" / toolchain))
        target = prefix / "src" / "lean" / path
        if target.is_file():
            return target
        return Path("$(lean --print-prefix)") / "src" / "lean" / path
    return ROOT / path


def print_prior_source(name):
    paths = (ROOT / "docs" / "Retired435.txt").read_text(encoding="utf-8").splitlines()
    if name not in paths:
        return False
    old = source(name).relative_to(ROOT).as_posix()
    print(f"To inspect the original source, run git show {PRIOR_REVISION}:{old}", file=sys.stderr)
    return True


def replacement(name):
    if source(name).is_file():
        return [name], []
    if name.startswith("ReasLib.NumberTheory.RiemannHypothesis."):
        for row in rows("RiemannHypothesis/Imports.tsv"):
            if row["former"] == name:
                return [row["current"]], []
    for row in rows("ModuleConsolidation.tsv"):
        if row["old_module"] == name:
            name = row["new_module"]
            if source(name).is_file():
                return [name], []
            break
    for row in rows("ImportMoves.tsv"):
        if row["old_module"] == name:
            return row["replacements"].split(), row["private_imports"].split()
    return None


def stacks_paths(name):
    for row in rows("StacksCore.tsv"):
        if row["source_module"] != name:
            continue
        for dest in row["destinations"].split():
            print(source(dest))
        extra = row["additional_tag_locations"]
        if extra != "-":
            for dest in extra.split():
                print("Additional Stacks tag location", source(dest), sep="\t", file=sys.stderr)
        return 0
    print(f"No StacksCore source module recorded for {name}", file=sys.stderr)
    return 1


def stacks_tag(tag):
    """Show the declaration site first. A tag can refer to several declarations."""
    seen = set()
    for row in rows("StacksTags.tsv"):
        if row["tag"] != tag:
            continue
        key = row["current_name"], row["registered_in"]
        if key in seen:
            continue
        seen.add(key)
        location = source(row["defined_in"])
        print(f"{location}:{row['line']}", row["current_name"], source(row["registered_in"]), sep="\t")
    if seen:
        return 0
    print(f"No StacksCore mapping for tag {tag}", file=sys.stderr)
    return 1


def comment_references(name):
    """Look up explicit Stacks references in the retired module's comments."""
    for row in rows("ImportMoves.tsv"):
        if row["old_module"] == name and row["comment_tags"] != "-":
            for tag in row["comment_tags"].split():
                print(f"https://stacks.math.columbia.edu/tag/{tag}")
            return 0
    print(f"No archived Stacks comment references for {name}", file=sys.stderr)
    return 1


def declaration_changes():
    """Include argument updates on declarations that kept their names."""
    yield from rows("CanonicalDeclarations.tsv")
    for row in rows("DeclarationArguments.tsv"):
        yield dict(previous_name=row["name"], previous_module=row["module"],
                   current_name=row["name"], current_module=row["module"],
                   change="arguments", arguments=row["arguments"])


def declaration(name, module=None):
    """Resolve a fully qualified old name and report argument changes if recorded."""
    found = False
    for row in declaration_changes():
        if row["previous_name"] != name or (module and module != row["previous_module"]):
            continue
        print(source(row["current_module"]), row["current_module"], row["current_name"],
              row["change"], row["arguments"], row["previous_module"], sep="\t")
        found = True
    if found:
        return 0
    print(f"No public declaration change recorded for {name}", file=sys.stderr)
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", nargs="?", type=module_name, help="ReasLib or StacksCore module name or .lean path")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--public", action="store_true", help="replace a public import")
    mode.add_argument("--paths", action="store_true", help="print source paths, including StacksCore destinations")
    mode.add_argument("--origins", action="store_true", help="show historical declarations and their current locations")
    mode.add_argument("--references", action="store_true", help="list Stacks links cited in a retired module's comments")
    mode.add_argument("--tag", metavar="TAG", help="show the location, Lean name and registration file for a StacksCore tag")
    mode.add_argument("--declaration", metavar="NAME", help="look up a changed public Lean name, optionally in its old module")
    args = parser.parse_args()
    if args.declaration is not None:
        return declaration(args.declaration, args.module)
    if args.tag is not None:
        if args.module is not None:
            parser.error("--tag takes a tag alone")
        if len(args.tag) != 4 or not args.tag.isascii() or not args.tag.isalnum():
            parser.error("expected a four-character Stacks tag such as 000C")
        return stacks_tag(args.tag.upper())
    if args.module is None:
        parser.error("specify a module, a source path, --declaration NAME or --tag TAG")
    if args.module.split(".")[0] == "StacksCore":
        if not args.paths:
            parser.error("use --paths to find adapted StacksCore results. Names and signatures can change")
        return stacks_paths(args.module)
    if args.references:
        return comment_references(args.module)
    if args.origins:
        found = False
        for row in rows("DeclarationOrigins.tsv"):
            if row["old_module"] != args.module:
                continue
            where = source(row["current_module"])
            print(f"{where}:{row['line']}", row["old_name"], row["current_name"], row["change"], sep="\t")
            found = True
        for row in declaration_changes():
            if row["previous_module"] != args.module:
                continue
            where = source(row["current_module"])
            print(where, row["previous_name"], row["current_name"], row["change"], sep="\t")
            found = True
        if not found and not print_prior_source(args.module):
            print("No declaration history recorded for this path. Omit --origins to look up imports.", file=sys.stderr)
        return 0 if found else 1
    pair = replacement(args.module)
    if pair is None:
        if print_prior_source(args.module):
            print("Try --origins for individual results. No complete import replacement is recorded.", file=sys.stderr)
        else:
            print(f"No active module or replacement imports recorded for {args.module}", file=sys.stderr)
        return 1
    exported, hidden = pair
    for public, names in [(args.public, exported), (False, hidden)]:
        for name in names:
            if args.paths:
                print(source(name))
            else:
                print(("public import " if public else "import ") + name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
