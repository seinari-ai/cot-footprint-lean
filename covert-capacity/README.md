# Reproducing the register-exposure evaluation

Start with [the corrected report](REPORT.md). The primary open-weight experiment evaluates **Qwen3-4B** (alongside Qwen3-0.6B and Qwen3-1.7B scaling checks), supplemented by hosted sanity checks on **Claude Haiku** (API calls) and **Gemini 4 Neon High** (tool-free agent session). The old claim of a large increase in Qwen3-4B copying under the hide prompt was a scoring error. The pre-registration and raw generations have not changed. The [current scoring](results/confirmation.json) normalizes LaTeX spacing in bit sequences and unescapes JSON braces in the final answer. It is a post-audit reanalysis of the same pairs.

## Offline reproduction

> **Public release note:** This repository includes all reports (`REPORT.md`, `CONFIRM.md`, `PHASE_1.md`–`PHASE_5.md`, `AUDIT_COVERT_CAPACITY.md`), the claim ledger (`conjectures.json`), analysis/scoring scripts (`scripts/*.py`), and compact summary outputs (`results/*.json`, `results/*.md`, `results/capacity_leakage.png`). Multi-megabyte raw transcript dumps (`results/*.jsonl`), activation arrays (`results/*.npz`), `pre-audit-freeze/`, `logs/`, `data/refusal_pairs.json`, and local request-routing/cluster scripts are omitted from the public repository.

With the full raw transcript archive present locally, run from this directory with Python 3, NumPy, SciPy and Matplotlib. The following sequence needs only local data and CPU time. It does not invoke a subject, an API, a model runtime or a network service. Leave assertions enabled.

```sh
set -e
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
(cd pre-audit-freeze && sha256sum -c logs/confirm_freeze.sha256)
sha256sum -c pre-audit-freeze/raw.sha256
python3 scripts/analysis.py > results/phase2.txt
python3 scripts/decoder.py > results/decoder.txt
python3 scripts/length.py > results/length.txt
for step in paired_dec score_confirm ablation_stats certificate neon check_monitors tables plot report_checks check; do
    python3 "scripts/$step.py"
done
sha256sum -c pre-audit-freeze/raw.sha256
```

- **Provenance.** The four entries in the original hash manifest apply inside `pre-audit-freeze/`, not to the revised live code. The snapshot also keeps the original scoring wrapper (not itself pre-registered), prior summaries and the withdrawn figure. `report_checks.py` replays the archived wrapper in a temporary directory and compares it to the archived JSON before checking the current results. `CONFIRM.md` preserves the hypothesis and exploratory counts as originally recorded; it is not a summary of the corrected results.
- **Answers and recovery.** `analysis.py` restores written responses stored in the runner’s thinking field when thinking was off (`cottext`). It separates the final answer before decoding, rejects truncated or undelivered answers, and scores parity and the public solution separately. `score_confirm.py` uses the same scorer. `formatting.py` normalizes horizontal spaces for decoding only, leaving the monitor and length inputs intact. It masks explicit assignments to the public variable tuple; a separately written register still counts. The decoder fits its copy probability on other register sizes and excludes controls from fitting. Current prediction arrays use `.json`, not the historical `.jsonl` suffix. Do not read the original runner’s answer flags, old prediction logs, `phase1*` or `p2_table*` as current scores.
- **Output map.** `phase2.json` contains all-call denominators and accuracy. `decoder.json`, `decoder_visible.json` and `paired_dec.json` contain full-trace, visible-only and paired recovery estimates. `length.json`, `order.json`, `reference.json` and `neon_score.json` cover output costs, the exhaustive census, the local-reader construction and the separate agent session. `tables.py` rebuilds the Markdown tables and `paired.json`; `plot.py` produces only `capacity_leakage.png`. `report_checks.json` records additional checks of the old contrast, the refusal denominators and the public-solution collision.
- **Monitors.** `check_monitors.py` replays the saved activation probe from stored features and weights, refits the word classifier on training IDs with SciPy, verifies its original calibration and transfer counts against `monitor.json` and `transfer.json`, and records the phrase control in `monitor_check.json`. The broader original fits in `score_monitors.py` and `transfer.py` also require scikit-learn; they are not needed for the check above. Changing the solver tolerance can move borderline scores. The held-out labels describe prompt assignment, not hidden intent.

## Local-only files and release review

**Do not distribute the working directory.** Before any public release, exclude or scrub all of the following. The first glob identifies the single local request adapter without embedding its service name here.

| Exclude or review | Why |
|---|---|
| `scripts/b*ker.py`, `scripts/run_claude*.py` | Local request routing, headers, configuration and system instructions |
| `data/refusal_pairs.json` | Verbatim system instructions attached to paired prompts |
| `results/raw_claude.jsonl` | Account metadata and raw replies |
| `scripts/*.sh`, `logs/` | Hostnames, paths, job identifiers and request records |
| `pre-audit-freeze/`, audit materials, acquisition scripts and other raw files | Superseded claims, local metadata or unreviewed text; retain the originals for provenance |

Build a separate allowlist of reviewed files rather than editing the archived evidence. Confirm external model naming and permissions for any redistributed transcripts before release. The phase notes describe the sequence of experiments; the report and rebuilt summaries take precedence.
