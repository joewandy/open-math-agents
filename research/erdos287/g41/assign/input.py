"""Enumerate just the chosen rows for the assignment trace."""
import json
from pathlib import Path
for key in json.loads(Path(__file__).with_name("signed.json").read_bytes())[-1]:
    row=tuple(map(int,key.split(","))) if key else ()
    print(len(row),*row)
