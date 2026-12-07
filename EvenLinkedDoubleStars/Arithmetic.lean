/-!
# Arithmetic of the Ramsey numbers of linked double stars

`f n m p` is the conjectured Ramsey number of the even-linked double star
`S_{2p}(n,m)` and `g n m p` that of the odd-linked double star `S_{2p+1}(n,m)`.
Every statement below is the arithmetic content of one step of the paper.
-/

namespace EvenLinkedDoubleStars

/-- Conjectured value of `r(S_{2p}(n,m))`. -/
def f (n m p : Nat) : Nat := max (2*n + 2*p - 1) (n + 2*m + 3*p - 1)

/-- Conjectured value of `r(S_{2p+1}(n,m))`. -/
def g (n m p : Nat) : Nat := max (2*n + 2*m + 2*p - 1) (n + m + 3*p + 1)

/-- Burr's bound `max(2 t₁ - 1, t₁ + 2 t₂ - 1)` for a tree with classes `t₁ ≥ t₂`. -/
def burr (t₁ t₂ : Nat) : Nat := max (2*t₁ - 1) (t₁ + 2*t₂ - 1)

/-- The even-linked double star has classes `n+p` and `m+p`; Burr's bound is `f`. -/
theorem burr_even (n m p : Nat) (hp : 1 ≤ p) : burr (n+p) (m+p) = f n m p := by
  unfold burr f; omega

/-- The odd-linked double star has classes `n+m+p` and `p+1`; Burr's bound is `g`. -/
theorem burr_odd (n m p : Nat) (hp : 1 ≤ p) : burr (n+m+p) (p+1) = g n m p := by
  unfold burr g; omega

/-- Shift invariance: `S_{2p+2}(n,m)` and `S_{2p}(n+1,m+1)` have the same value. -/
theorem f_shift (n m p : Nat) (hp : 1 ≤ p) : f (n+1) (m+1) p = f n m (p+1) := by
  unfold f; omega

/-- In the Burr regime `n ≥ 2m+p` the value is `2n+2p-1`. -/
theorem f_burr_regime (n m p : Nat) (hp : 1 ≤ p) (h : 2*m + p ≤ n) :
    f n m p = 2*n + 2*p - 1 := by
  unfold f; omega

/-- Burr regime reduction: raising `m` to `⌊(n-p)/2⌋` keeps the value. -/
theorem burr_regime_reduction (n m p : Nat) (hp : 1 ≤ p) (h : 2*m + p ≤ n) :
    m ≤ (n - p)/2 ∧ (n - p)/2 ≤ n ∧ 2*((n-p)/2) + p ≤ n ∧
    f n ((n - p)/2) p = f n m p := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold f; omega

/-- Theorem 1 (arithmetic): for `n ≥ 3p-4` and `m ≤ p-3`, the star size
`m' = ⌊(n-p)/2⌋` lies in the range `p-2 ≤ m' ≤ n` of the known theorem, exceeds `m`,
and has the same value. -/
theorem large_star (n m p : Nat) (hp : 5 ≤ p) (hm : 2 ≤ m) (hmp : m + 3 ≤ p)
    (hn : 3*p ≤ n + 4) :
    p - 2 ≤ (n - p)/2 ∧ m ≤ (n - p)/2 ∧ (n - p)/2 ≤ n ∧ 2 ≤ (n - p)/2 ∧
    f n ((n - p)/2) p = 2*n + 2*p - 1 ∧ f n m p = 2*n + 2*p - 1 := by
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩ <;> (unfold f; omega)

/-- Theorem 3 (arithmetic): with `j = ⌈(p-2-m)/2⌉` the shifted star
`S_{2(p-j)}(n+j, m+j)` lies in the known range and keeps the value. -/
theorem shift_to_known (n m p : Nat) (hm : 2 ≤ m) (hnm : m ≤ n) (hmp : m + 3 ≤ p) :
    let j := (p - 1 - m) / 2
    1 ≤ j ∧ 2 ≤ p - j ∧ (p - j) - 2 ≤ m + j ∧ m + j ≤ n + j ∧
    f (n + j) (m + j) (p - j) = f n m p := by
  intro j
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  unfold f; omega

/-- Every intermediate level `i ≤ j` of the descent keeps the value. -/
theorem shift_levels (n m p i : Nat) (hi : i + 2 ≤ p) :
    f (n + i) (m + i) (p - i) = f n m p := by
  unfold f; omega

/-- Theorem 4 (arithmetic): with `a = p-2-m`, the star `S_{2(p-a)}(n+2a, m)` lies
in the known range, and its value does not exceed `f n m p` when `n ≤ 4m-p+4`. -/
theorem two_step_to_known (n m p : Nat) (hm : 2 ≤ m) (hnm : m ≤ n) (hmp : m + 3 ≤ p)
    (hn : n + p ≤ 4*m + 4) :
    let a := p - 2 - m
    1 ≤ a ∧ p - a = m + 2 ∧ (p - a) - 2 ≤ m ∧ m ≤ n + 2*a ∧
    f (n + 2*a) m (p - a) ≤ f n m p := by
  intro a
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  unfold f; omega

/-- The vertex count left over in the extremal colourings of the lower bound. -/
theorem lower_bound_sizes (n m p : Nat) (hp : 1 ≤ p) :
    f n m p - 1 ≥ 2*(n + p - 1) ∧ f n m p - 1 ≥ (n + m + 2*p - 1) + (m + p - 1) := by
  unfold f; omega

end EvenLinkedDoubleStars
