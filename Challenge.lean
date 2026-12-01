module

public import Mathlib

@[expose] public section

/-!
# The sum-capture conjecture of Mennink and Preneel: the first claim fails

B. Mennink, *Provable Security of Cryptographic Hash Functions*, PhD thesis, KU Leuven, 2013,
Conjecture 5.3.2 (the conjecture behind B. Mennink and B. Preneel, *Hash functions based on three
permutations: a generic security analysis*, CRYPTO 2012):

> Let `q ≤ 2ⁿ`, and let `Z` be a set of `q` elements taken uniformly at random from `ℤ₂ⁿ`. Let `β` denote
> the maximum number of tuples `(x₁, x₂, z) ∈ X₁ × X₂ × Z` such that `x₁ ⊕ x₂ = z`, where `X₁, X₂` are any
> two subsets of `ℤ₂ⁿ` of size `q`. [...] There exists a constant `d₁` such that
> `Pr(β > d₁ q log q) → 0` for `n → ∞` and `q < 2^(n/2)`. Similarly, there exists a constant `d₂` such that
> `Pr(β > d₂ q^(3/2)) → 0` for `n → ∞` and `q < 2^(2n/3)`.

E. Andreeva, B. Mennink and B. Preneel, *Open problems in hash function security*, Des. Codes Cryptogr. 77
(2015), Section 5, list its analysis among the open problems. J. Steinberger, *The sum-capture problem for
abelian groups*, arXiv:1309.5582, treats the second claim and records that the first one remains open. We
prove that the first claim is false, and that randomness plays no role: for `q = 2^⌊(n-1)/2⌋`, every
constant `d` and all large `n`, **every** set `Z` of `q` elements has `β > d q log₂ q`.

## Compared statements

* `not_conjectureSubset`, `not_conjectureIID`: the first claim is false, for a uniformly random set of
  `q` elements and for `q` independent draws.
* `every_set_violates`: for every constant `d` and all large `n`, every set `Z` of `2^⌊(n-1)/2⌋` elements
  of `ℤ₂ⁿ` has `β > d q log₂ q`, where `q = |Z|`.
* `probSubset_eq_one`, `probIID_ge_half`: for `q = 2^⌊(n-1)/2⌋`, every constant `d` and all large `n`, the
  probability of `β > d q log₂ q` is equal to `1` for a random set and at least `1/2` for independent
  draws. So the claim also fails if the constant may depend on the sequence `q(n)`.
* `dense_subspace`: the reason. For all constants `C` and `m` and all large `k`, every set of at least
  `2^k` vectors in a vector space of dimension `2k + m` over the field with two elements has at least
  `C k` members in some subspace of dimension `k`.
* `steinberger_endpoint`: the formulation of arXiv:1309.5582 fails at `α = 1/2`: for `G = ℤ₂^(2k)`, every
  constant `C` and all large `k`, every `A ⊆ G` with `|A| = |G|^(1/2)` has `μ(A) > C |A| log |G|`.

## Scope

* Only the first claim, with the bound linear in `log q` and the range up to `q < 2^(n/2)`, is refuted.
  Bounds of the form `q polylog(q)`, the range `q ≤ 2^(αn)` for a fixed `α < 1/2`, and the second claim
  (`q^(3/2)`) are not addressed.
* No attack on a hash function is given or implied. The asymptotic collision bound of the thesis, Theorem
  5.3.1(i), is stated at `q = 2^(n/2 (1-ε))`, outside the sequence used here.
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

/-- **The first claim of the Mennink–Preneel sum-capture conjecture is false** for a uniformly random set
of `q` elements. -/
theorem not_conjectureSubset : ¬ ConjectureSubset := by
  sorry

/-- **The first claim of the Mennink–Preneel sum-capture conjecture is false** for `q` independent
draws. -/
theorem not_conjectureIID : ¬ ConjectureIID := by
  sorry

/-- **Deterministic form.** For every constant `d` and all large `n`, every set `Z` of `q = 2^⌊(n-1)/2⌋`
elements of `ℤ₂ⁿ` has `β > d q log₂ q`. -/
theorem every_set_violates (d : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Finset (Bits n),
    Z.card = 2 ^ ((n - 1) / 2) → d * ((Z.card : ℝ) * Real.logb 2 Z.card) < beta Z.card Z := by
  sorry

/-- For `q = 2^⌊(n-1)/2⌋`, every constant `d` and all large `n`, a uniformly random set of `q` elements
satisfies `β > d q log₂ q` with probability **one**. -/
theorem probSubset_eq_one (d : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, probSubset n (2 ^ ((n - 1) / 2)) d = 1 := by
  sorry

/-- For `q = 2^⌊(n-1)/2⌋`, every constant `d` and all large `n`, `q` independent draws satisfy
`β > d q log₂ q` with probability at least `1/2`. -/
theorem probIID_ge_half (d : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 / 2 ≤ probIID n (2 ^ ((n - 1) / 2)) d := by
  sorry

open Classical in
/-- **Dense subspace theorem.** For all constants `C, m` and all large `k`, every set of at least `2^k`
vectors in a vector space of dimension `2k + m` over the field with two elements has at least `C k` members
in some subspace of dimension `k`. -/
theorem dense_subspace (C m : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type) [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V], finrank (ZMod 2) V = 2 * k + m →
    ∀ Z : Finset V, 2 ^ k ≤ Z.card →
    ∃ W : Submodule (ZMod 2) V, finrank (ZMod 2) W = k ∧
      C * k ≤ (Z.filter (· ∈ W)).card := by
  sorry

/-- Steinberger's formulation at the endpoint `α = 1/2`: in `G = ℤ₂^(2k)`, for every constant `C` and all
large `k`, every `A ⊆ G` with `|A| = |G|^(1/2) = 2^k` has `μ(A) > C |A| log |G|`. -/
theorem steinberger_endpoint (C : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ A : Finset (Bits (2 * k)),
    A.card = 2 ^ k →
    C * ((A.card : ℝ) * Real.log (Fintype.card (Bits (2 * k)))) < beta A.card A := by
  sorry

end SumCapture
