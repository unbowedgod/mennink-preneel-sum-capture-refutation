module

public import SumCapture.Sequence

@[expose] public section

/-!
# The proved statements

Proofs of the statements of `Challenge.lean` from the development in `SumCapture/`. The definitions are in
`SumCapture/Defs.lean`, word for word as in `Challenge.lean`.
-/

open Finset Module

namespace SumCapture

/-- **The first claim of the Mennink–Preneel sum-capture conjecture is false** for a uniformly random set
of `q` elements. -/
theorem not_conjectureSubset : ¬ ConjectureSubset := by
  rintro ⟨d, hd⟩
  have ht := hd badQ tendsto_badQ badQ_lt
  obtain ⟨n₀, h⟩ := probSubset_badQ d
  have he : ∀ᶠ n in Filter.atTop, probSubset n (badQ n) d < 1 :=
    ht.eventually (gt_mem_nhds one_pos)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 he
  have h1 := ha (max a n₀) (le_max_left _ _)
  rw [h _ (le_max_right _ _)] at h1
  exact lt_irrefl _ h1

/-- **The first claim of the Mennink–Preneel sum-capture conjecture is false** for `q` independent
draws. -/
theorem not_conjectureIID : ¬ ConjectureIID := by
  rintro ⟨d, hd⟩
  have ht := hd badQ tendsto_badQ badQ_lt
  obtain ⟨n₀, h⟩ := probIID_badQ d
  have he : ∀ᶠ n in Filter.atTop, probIID n (badQ n) d < 1 / 2 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 he
  have h1 := ha (max a n₀) (le_max_left _ _)
  exact absurd (h _ (le_max_right _ _)) (not_le.2 h1)

/-- **Deterministic form.** For every constant `d` and all large `n`, every set `Z` of `q = 2^⌊(n-1)/2⌋`
elements of `ℤ₂ⁿ` has `β > d q log₂ q`. -/
theorem every_set_violates (d : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Finset (Bits n),
    Z.card = 2 ^ ((n - 1) / 2) → d * ((Z.card : ℝ) * Real.logb 2 Z.card) < beta Z.card Z := by
  obtain ⟨n₀, h⟩ := every_set_badQ d
  refine ⟨n₀ + 1, fun n hn Z hZ => ?_⟩
  rw [← badQ_of_pos (by omega)] at hZ
  rw [hZ]
  exact h n (by omega) Z hZ

/-- For `q = 2^⌊(n-1)/2⌋`, every constant `d` and all large `n`, a uniformly random set of `q` elements
satisfies `β > d q log₂ q` with probability **one**. -/
theorem probSubset_eq_one (d : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, probSubset n (2 ^ ((n - 1) / 2)) d = 1 := by
  obtain ⟨n₀, h⟩ := probSubset_badQ d
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  rw [← badQ_of_pos (by omega)]
  exact h n (by omega)

/-- For `q = 2^⌊(n-1)/2⌋`, every constant `d` and all large `n`, `q` independent draws satisfy
`β > d q log₂ q` with probability at least `1/2`. -/
theorem probIID_ge_half (d : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 / 2 ≤ probIID n (2 ^ ((n - 1) / 2)) d := by
  obtain ⟨n₀, h⟩ := probIID_badQ d
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  rw [← badQ_of_pos (by omega)]
  exact h n (by omega)

open Classical in
/-- **Dense subspace theorem.** For all constants `C, m` and all large `k`, every set of at least `2^k`
vectors in a vector space of dimension `2k + m` over the field with two elements has at least `C k` members
in some subspace of dimension `k`. -/
theorem dense_subspace (C m : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type) [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V], finrank (ZMod 2) V = 2 * k + m →
    ∀ Z : Finset V, 2 ^ k ≤ Z.card →
    ∃ W : Submodule (ZMod 2) V, finrank (ZMod 2) W = k ∧
      C * k ≤ (Z.filter (· ∈ W)).card :=
  dense_subspace_aux C m

/-- Steinberger's formulation at the endpoint `α = 1/2`: in `G = ℤ₂^(2k)`, for every constant `C` and all
large `k`, every `A ⊆ G` with `|A| = |G|^(1/2) = 2^k` has `μ(A) > C |A| log |G|`. -/
theorem steinberger_endpoint (C : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ A : Finset (Bits (2 * k)),
    A.card = 2 ^ k →
    C * ((A.card : ℝ) * Real.log (Fintype.card (Bits (2 * k)))) < beta A.card A := by
  obtain ⟨k₀, h⟩ := every_set 0 (max C 0 * 2)
  refine ⟨k₀, fun k hk A hA => ?_⟩
  have h1 := h k hk A hA
  rw [hA, card_Bits]
  refine lt_of_le_of_lt ?_ h1
  have e1 : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
    push_cast
    rw [Real.logb_pow]
    simp
  have e2 : Real.log ((2 ^ (2 * k) : ℕ) : ℝ) = 2 * k * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [e1, e2]
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * (2 * k) := by positivity
  have hm : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  calc C * (((2 ^ k : ℕ) : ℝ) * (2 * k * Real.log 2))
      = C * (((2 ^ k : ℕ) : ℝ) * (2 * k)) * Real.log 2 := by ring
    _ ≤ max C 0 * (((2 ^ k : ℕ) : ℝ) * (2 * k)) * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ hl0
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hb
    _ ≤ max C 0 * (((2 ^ k : ℕ) : ℝ) * (2 * k)) * 1 :=
        mul_le_mul_of_nonneg_left hl (by positivity)
    _ = max C 0 * 2 * (((2 ^ k : ℕ) : ℝ) * k) := by ring

end SumCapture
