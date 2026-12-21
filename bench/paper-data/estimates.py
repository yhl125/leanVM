"""Recompute the paper's two leanVM step estimates with Python 3.10 or later."""
import json
from pathlib import Path

data = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf-8"))
cap = data["execution_cap"]
print(data["scope"], data["pricing"])
print("Both models exclude", data["excluded"])
for model in data["models"]:
    print(model["name"], model["input"])
    if "additional_exclusions" in model:
        print("Also excluded", model["additional_exclusions"])
    total = 0
    for row in model["components"]:
        steps = row["count"] * row["maximum"]
        if steps != row["steps"]:
            raise ValueError(row["operation"])
        total += steps
    print(f"{total:,} steps ({total:.2e}), about {round(total / cap, -1):,.0f} caps of {cap:,}")
