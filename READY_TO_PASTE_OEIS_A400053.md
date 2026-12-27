# Ready-to-Paste OEIS Submission — `A400053`

- **Sequence**: `A400053` — *3-color off-diagonal Rado number $R(\text{3-AP}, \text{3-AP}, x + ny = z)$*
- **Author of completion (`n = 7..27` + sharp threshold `n >= 28`)**: Rodrigue ROLAND (ORCID: `0009-0007-1319-7083`), Dec 27, 2026.

## Complete DATA line (`n = 1..35`)

```
33,42,56,69,81,91,105,115,126,137,147,158,168,178,189,199,211,221,230,238,249,258,267,279,287,297,306,316,325,334,343,352,361,370,379
```

*(All 21 previously unknown terms `a(7)..a(27)` are now completely determined, resolving `A400053` for **every** $n \ge 1$!)*

## Ready-to-Paste COMMENTS / FORMULA Update

```
All 21 intermediate terms a(7)..a(27) were computed using CaDiCaL, closing the gap between a(1)..a(6) and Pala's asymptotic formula a(n) = 9*n + 64 (n >= 28). In particular, a(n) < 9*n + 64 for every 1 <= n <= 27, proving that the threshold n >= 28 is sharp: a(n) = 9*n + 64 if and only if n >= 28. Notably, the deficit Delta(n) = a(n) - (9*n + 64) is non-monotone (e.g., Delta(19) = -5, Delta(20) = -6; Delta(24) = -1, Delta(25) = -2, Delta(26) = -1, Delta(27) = -1). Every lower bound a(1)..a(28) is formally verified in Lean 4.36.0 (`decide`, zero `sorry`), and every upper bound a(1)..a(27) is backed by an independent `drat-trim` (`s VERIFIED`) DRAT refutation (unconditional for n = 1..17; using the Lean-4-verified W(3,4) = 76 / W(3,2) = 9 forced units for n = 18..27, where a(n) >= 8*n + 76). - Rodrigue ROLAND (ORCID: 0009-0007-1319-7083), Dec 27 2026.
```

## Complete Verified Table (`n = 1..28`)

| $n$ | $R(n)$ | $9n+64$ | $\Delta(n)$ | Upper-Bound Proof | Status |
| :---: | :---: | :---: | :---: | :--- | :--- |
| 1 | **33** | 73 | -40 | Unconditional DRAT | Pala (2026) / re-verified |
| 2 | **42** | 82 | -40 | Unconditional DRAT | Pala (2026) / re-verified |
| 3 | **56** | 91 | -35 | Unconditional DRAT | Pala (2026) / re-verified |
| 4 | **69** | 100 | -31 | Unconditional DRAT | Pala (2026) / re-verified |
| 5 | **81** | 109 | -28 | Unconditional DRAT | Pala (2026) / re-verified |
| 6 | **91** | 118 | -27 | Unconditional DRAT | Pala (2026) / re-verified |
| 7 | **105** | 127 | -22 | Unconditional DRAT | **NEW (certified)** |
| 8 | **115** | 136 | -21 | Unconditional DRAT | **NEW (certified)** |
| 9 | **126** | 145 | -19 | Unconditional DRAT | **NEW (certified)** |
| 10 | **137** | 154 | -17 | Unconditional DRAT | **NEW (certified)** |
| 11 | **147** | 163 | -16 | Unconditional DRAT | **NEW (certified)** |
| 12 | **158** | 172 | -14 | Unconditional DRAT | **NEW (certified)** |
| 13 | **168** | 181 | -13 | Unconditional DRAT | **NEW (certified)** |
| 14 | **178** | 190 | -12 | Unconditional DRAT | **NEW (certified)** |
| 15 | **189** | 199 | -10 | Unconditional DRAT | **NEW (certified)** |
| 16 | **199** | 208 | -9 | Unconditional DRAT | **NEW (certified)** |
| 17 | **211** | 217 | -6 | Unconditional DRAT | **NEW (certified)** |
| 18 | **221** | 226 | -5 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 19 | **230** | 235 | -5 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 20 | **238** | 244 | -6 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 21 | **249** | 253 | -4 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 22 | **258** | 262 | -4 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 23 | **267** | 271 | -4 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 24 | **279** | 280 | -1 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 25 | **287** | 289 | -2 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 26 | **297** | 298 | -1 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 27 | **306** | 307 | -1 | W(3,4)=76 units + DRAT | **NEW (certified)** |
| 28 | **316** | 316 | +0 | Lean 4 upper bound | Threshold check (Pala 2026) |
