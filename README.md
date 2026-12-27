# Complete Determination and Sharp Asymptotic Threshold of OEIS `A400053`

**3-Color Off-Diagonal Rado Numbers $R(\text{3-AP}, \text{3-AP}, x + ay = z)$ for all $a \ge 1$**

- **Author**: Rodrigue Roland (Haute École de la Province de Liège, Belgium — ORCID [`0009-0007-1319-7083`](https://orcid.org/0009-0007-1319-7083))
- **Preprint PDF**: [`rado_a400053_complete.pdf`](rado_a400053_complete.pdf)
- **Prior work extended**: Dominik Pala (Dec 2026, DOI [`10.5281/zenodo.24476657`](https://doi.org/10.5281/zenodo.24476657)), who computed $a = 1 \dots 6$ and proved $R(a) = 9a + 64$ for all $a \ge 28$, leaving all $21$ intermediate values $7 \le a \le 27$ open.

## Main Results

1. **Complete Determination of all 21 Missing Terms (`a = 7..27`)** — solving OEIS `A400053` for every $a \ge 1$:
   ```
   33, 42, 56, 69, 81, 91, 105, 115, 126, 137, 147, 158, 168, 178, 189, 199, 211, 221, 230, 238, 249, 258, 267, 279, 287, 297, 306, 316
   ```
2. **Sharp Asymptotic Threshold Theorem**:
   $$R(a) = 9a + 64 \iff a \ge 28.$$
   Every $1 \le a \le 27$ has strict deficit $\Delta(a) = R(a) - (9a + 64) < 0$, culminating in $R(27) = 306 < 307$ while $R(28) = 316$.
3. **Non-Monotone Deficit Phenomenon**:
   $\Delta(a)$ unexpectedly retreats at $a = 20$ (`-5 -> -6 -> -4`) and $a = 25$ (`-1 -> -2 -> -1`).

## Triple Formal Certification

| Layer | Artifact | Status |
| :--- | :--- | :--- |
| **Lean 4.36.0** (0 `sorry`, 0 Mathlib, standard axioms only) | [`RadoA400053Complete.lean`](RadoA400053Complete.lean) | **28/28** maximal witnesses (`decide` on `Nat` bitmasks) + `w32_eq_9` + `shifted_4ap` + `forced_units_w34` + `strict_deficit_below_28` |
| **DRAT (`drat-trim`)** | [`certificates/`](certificates/) | **27/27** `s VERIFIED` (0 RAT lemmas, 100% pure RUP, `10,027,654` core lemmas, `299,722,128` resolution steps) |
| **Independent Python Verifier** | [`verify_all_28.py`](verify_all_28.py) | **28/28** witnesses + **27/27** byte-exact CNFs + **27/27** `drat-trim` logs PASS |

## Quick Verification

```bash
# 1. Zero-dependency Python verification (~1 second)
python verify_all_28.py

# 2. Pure Lean 4.36.0 kernel verification (~2 seconds, exit 0, 0 sorry)
lean RadoA400053Complete.lean
```

## License

MIT / CC-BY-4.0 (code and formal proofs under MIT; manuscript and data under CC-BY-4.0).
