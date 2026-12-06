"""Search the public ReasLib Lean declaration index."""

import argparse
import json
import sys
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ENDPOINT = "https://atlas.reaslab.io/api/v1/search/reaslib/search"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", nargs="+", help="Mathematical statement or Lean name")
    parser.add_argument("--mode", choices=("semantic", "keyword"), default="semantic")
    parser.add_argument("--limit", type=int, default=10, help="Maximum hits per query")
    args = parser.parse_args()

    queries = [query.strip() for query in args.query]
    if len(queries) > 8 or any(not 1 <= len(query) <= 2000 for query in queries):
        parser.error("Provide 1–8 queries of 1–2,000 characters each.")
    if not 1 <= args.limit <= 100:
        parser.error("--limit must be between 1 and 100.")

    request = Request(
        ENDPOINT,
        data=json.dumps(
            {"query": queries, "num_results": args.limit, "mode": args.mode}
        ).encode("utf-8"),
        headers={
            "Accept": "application/json",
            "Content-Type": "application/json",
            "User-Agent": "ReasLib-Search/1.0",
        },
        method="POST",
    )
    try:
        with urlopen(request, timeout=30) as response:
            results = json.load(response)
    except HTTPError as error:
        parser.exit(1, f"ReasLib Search returned HTTP {error.code}: {error.reason}\n")
    except (URLError, TimeoutError) as error:
        parser.exit(1, f"ReasLib Search request failed: {error}\n")
    except (json.JSONDecodeError, UnicodeDecodeError):
        parser.exit(1, "ReasLib Search returned invalid JSON.\n")

    json.dump(results, sys.stdout, ensure_ascii=False, indent=2)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
