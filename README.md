# even-linked-double-stars

Lean 4 formalization accompanying the paper
*On the Ramsey Numbers of Even-Linked Double Stars* by Deep Bhattacharjee, Ushashi Bhattacharya and Catherine Demetriades.

`f n m p = max(2n+2p-1, n+2m+3p-1)` is the conjectured Ramsey number of the even-linked double star
`S_{2p}(n,m)`, and `g n m p = max(2n+2m+2p-1, n+m+3p+1)` that of the odd-linked double star `S_{2p+1}(n,m)`.

| Lean theorem | Content |
|---|---|
| `burr_even`, `burr_odd` | Burr's bound for the two families equals `f` and `g` |
| `f_shift`, `shift_levels` | `f(n+i, m+i, p-i) = f(n, m, p)` |
| `f_burr_regime`, `burr_regime_reduction` | in the range `n ≥ 2m+p`, raising `m` to `⌊(n-p)/2⌋` keeps the value |
| `large_star` | arithmetic of the theorem for `n ≥ 3p-4` |
| `shift_to_known` | the shortened star of the `m`-polarized reduction lies in the known range |
| `two_step_to_known` | the shortened star of the `n`-polarized reduction lies in the known range when `n ≤ 4m-p+4` |
| `lower_bound_sizes` | vertex counts of the two lower-bound colourings |

Build with `lake build`; `lake env lean Axioms.lean` prints the axioms of every theorem
(only `propext`, `Quot.sound` and `Classical.choice`).

Toolchain: `leanprover/lean4:v4.36.0`, no dependencies.
