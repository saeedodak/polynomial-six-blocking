"""Run after lax build --replay . at the repository root."""
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
record = json.loads((root / "build-output.json").read_text(encoding="utf-8"))


def require(condition, message):
    if not condition:
        raise SystemExit(message)


require(record["id"] == "lax-790473", "Expected lax-790473.")
require(record.get("localValidation", {}).get("replay") is True,
        "Run lax build --replay . first.")
claims = {s["id"] for c in record["concepts"] for s in c["statements"]}
proofs = record["proofs"]
proved = {p["conclusion"] for p in proofs}
require(claims == proved, f"Unmatched statements or proofs: {claims ^ proved}")
require(len(proofs) == len(claims) == 12, "Unexpected number of claims or proofs.")
for p in proofs:
    require(p["assumptions"] == [], f"Unexpected assumptions in {p['id']}.")
print(f"{len(proved)} statements, all proved without assumptions.", flush=True)

paper = record["paper"]
pdf = (root / "paper.pdf").read_bytes()
require(hashlib.sha256(pdf).hexdigest() == paper["pdf"]["digest"],
        "paper.pdf does not match the recorded PDF.")
marks = paper["marks"]
linked = {m["id"] for m in marks if m["kind"] == "proof"}
missing = {p["id"] for p in proofs} - linked
require(not missing, f"Proofs not linked from the paper: {missing}")
print(f"{len(marks)} annotated passages on {paper['pdf']['pages']} pages. "
      f"All {len(linked)} proofs linked.", flush=True)
subprocess.run(["lake", "env", "lean", "../verification/Audit.lean"],
               cwd=root / "proofs", check=True)

