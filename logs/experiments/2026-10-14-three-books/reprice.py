"""Reproduce reference costs from preserved response usage and official rates."""

import json
from collections import defaultdict
from datetime import datetime
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main() -> None:
    pricing = json.loads((ROOT / "pricing.json").read_text())
    totals = defaultdict(lambda: {"responses": 0, "estimated_usd": Decimal(0)})
    seen = set()
    for line in (ROOT / "responses.jsonl").read_text().splitlines():
        event = json.loads(line)
        assert event["id"] not in seen, event["id"]
        seen.add(event["id"])
        time = datetime.fromisoformat(event["time"])
        assert time.utcoffset().total_seconds() == 0
        assert time.date().isoformat() in pricing["nonholiday_dates_checked"]
        hour = time.hour + time.minute / 60 + time.second / 3600
        peak = time.weekday() < 5 and (1 <= hour < 4 or 6 <= hour < 10)
        period = "peak" if peak else "off_peak"
        rates = pricing["models"][event["model"]][period]
        usage = event["usage"]
        assert 0 <= usage["cached_input_tokens"] <= usage["input_tokens"]
        assert usage["total_tokens"] == usage["input_tokens"] + usage["output_tokens"]
        cost = (
            (usage["input_tokens"] - usage["cached_input_tokens"])
            * Decimal(str(rates["input"]))
            + usage["cached_input_tokens"] * Decimal(str(rates["cached_input"]))
            + usage["output_tokens"] * Decimal(str(rates["output"]))
        ) / Decimal(1_000_000)
        groups = [event["scope"], f"{event['scope']}/{period}"]
        if event.get("book"):
            groups.append(f"book/{event['book']}")
        for group in groups:
            entry = totals[group]
            entry["responses"] += 1
            entry["estimated_usd"] += cost
            for key, value in usage.items():
                entry[key] = entry.get(key, 0) + value
    for entry in totals.values():
        entry["estimated_usd"] = str(entry["estimated_usd"])
    (ROOT / "official-cost-summary.json").write_text(
        json.dumps(dict(totals), ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps({key: value for key, value in totals.items() if "/" not in key}))


if __name__ == "__main__":
    main()
