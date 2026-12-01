module

public import Mathlib

@[expose] public section

/-!
# Definitions used in the statements

These declarations are the ones of `Challenge.lean`, word for word; Comparator checks that they agree.
-/

open Finset Module

namespace SumCapture

/-- `ℤ₂ⁿ`, the bit strings of length `n` with bitwise XOR as addition. -/
abbrev Bits (n : ℕ) : Type := Fin n → ZMod 2

/-- The number of triples `(x₁, x₂, z) ∈ X₁ × X₂ × Z` with `x₁ ⊕ x₂ = z`. -/
def hits {n : ℕ} (X₁ X₂ Z : Finset (Bits n)) : ℕ :=
  ((X₁ ×ˢ X₂ ×ˢ Z).filter fun t => t.1 + t.2.1 = t.2.2).card

/-- `β`: the maximum of `hits X₁ X₂ Z` over all sets `X₁` and `X₂` of `q` bit strings. -/
def beta {n : ℕ} (q : ℕ) (Z : Finset (Bits n)) : ℕ :=
  ((univ.powersetCard q) ×ˢ (univ.powersetCard q)).sup fun X => hits X.1 X.2 Z

open Classical in
/-- `Pr(β > d q log₂ q)` when `Z` is a uniformly random set of `q` elements of `ℤ₂ⁿ`. -/
noncomputable def probSubset (n q : ℕ) (d : ℝ) : ℝ :=
  (((univ : Finset (Bits n)).powersetCard q).filter fun Z =>
      d * (q * Real.logb 2 q) < beta q Z).card / ((univ : Finset (Bits n)).powersetCard q).card

open Classical in
/-- `Pr(β > d q log₂ q)` when `Z = {z₁, …, z_q}` for independent uniformly random `zᵢ ∈ ℤ₂ⁿ`. Repeated
values are counted once in `β`; counting them with multiplicity only makes `β` larger. -/
noncomputable def probIID (n q : ℕ) (d : ℝ) : ℝ :=
  ((univ : Finset (Fin q → Bits n)).filter fun z =>
      d * (q * Real.logb 2 q) < beta q (univ.image z)).card
    / (univ : Finset (Fin q → Bits n)).card

/-- The first claim of the **Mennink–Preneel conjecture**, for a random set `Z` of `q` elements: there is
a constant `d` with `Pr(β > d q log q) → 0` for `n → ∞` and `q < 2^(n/2)`, that is, along every
sequence `q(n) < 2^(n/2)`. Only sequences with `q(n) → ∞` are considered. This makes the claim weaker and
leaves out the degenerate case `q = 1`, in which `β = 1 > 0 = d q log q` for every `Z`. -/
def ConjectureSubset : Prop :=
  ∃ d : ℝ, ∀ q : ℕ → ℕ, Filter.Tendsto q Filter.atTop Filter.atTop →
    (∀ n, (q n : ℝ) < 2 ^ ((n : ℝ) / 2)) →
      Filter.Tendsto (fun n => probSubset n (q n) d) Filter.atTop (nhds 0)

/-- The same claim when the `q` elements of `Z` are drawn independently. -/
def ConjectureIID : Prop :=
  ∃ d : ℝ, ∀ q : ℕ → ℕ, Filter.Tendsto q Filter.atTop Filter.atTop →
    (∀ n, (q n : ℝ) < 2 ^ ((n : ℝ) / 2)) →
      Filter.Tendsto (fun n => probIID n (q n) d) Filter.atTop (nhds 0)

end SumCapture
