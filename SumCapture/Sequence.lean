module

public import SumCapture.Defs
public import SumCapture.Dense

@[expose] public section

/-!
# From dense subspaces to the conjecture

A subspace `W` of dimension `k` gives `β ≥ 2^k |Z ∩ W|` (take `X₁ = X₂ = W`). With the dense subspace theorem
this makes `β > d q log₂ q` for **every** set `Z` of `q = 2^⌊(n-1)/2⌋` elements, once `n` is large.
-/

open Finset Module

namespace SumCapture

open Classical in
/-- A `k`-dimensional subspace `W` gives `β ≥ 2^k |Z ∩ W|` for `q = 2^k` (take `X₁ = X₂ = W`). -/
lemma beta_ge_subspace {n k : ℕ} (Z : Finset (Bits n)) (W : Submodule (ZMod 2) (Bits n))
    (hW : finrank (ZMod 2) W = k) :
    2 ^ k * (Z.filter (· ∈ W)).card ≤ beta (2 ^ k) Z := by
  set X : Finset (Bits n) := univ.filter (· ∈ W) with hX
  have hXc : X.card = 2 ^ k := by
    have h := card_two (Q := W)
    rw [hW] at h
    rw [← h, hX, Fintype.card_subtype]
  have hle : hits X X Z ≤ beta (2 ^ k) Z :=
    le_sup (f := fun X : Finset (Bits n) × Finset (Bits n) => hits X.1 X.2 Z)
      (b := (X, X)) (by simp [mem_powersetCard, hXc])
  refine le_trans ?_ hle
  rw [← hXc, ← card_product]
  apply card_le_card_of_injOn fun p => (p.1, p.1 + p.2, p.2)
  · rintro ⟨x, z⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, hX, mem_filter, mem_univ, true_and] at hp
    simp only [mem_coe, mem_filter, mem_product, hX, mem_univ, true_and]
    refine ⟨⟨hp.1, add_mem hp.1 hp.2.2, hp.2.1⟩, ?_⟩
    rw [← add_assoc, add_self', zero_add]
  · rintro ⟨x, z⟩ _ ⟨x', z'⟩ _ h
    simp only [Prod.mk.injEq] at h
    simp [h.1, h.2.2]

/-- Deterministic form: for `n = 2 k + m`, `q = 2^k` and `k` large, **every** `q`-element set `Z`
satisfies `β > d q log₂ q`. -/
theorem every_set (m : ℕ) (d : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ Z : Finset (Bits (2 * k + m)),
    Z.card = 2 ^ k →
    d * (((2 ^ k : ℕ) : ℝ) * Real.logb 2 ((2 ^ k : ℕ) : ℝ)) < beta (2 ^ k) Z := by
  classical
  obtain ⟨C, hC⟩ := exists_nat_gt d
  obtain ⟨k₀, h⟩ := dense_subspace_aux C m
  refine ⟨k₀ + 1, fun k hk Z hZ => ?_⟩
  obtain ⟨W, hW, hWc⟩ := h k (by omega) (Bits (2 * k + m)) (by simp) Z hZ.ge
  have h1 := beta_ge_subspace Z W hW
  have h2 : ((2 ^ k * (C * k) : ℕ) : ℝ) ≤ beta (2 ^ k) Z := by
    exact_mod_cast (Nat.mul_le_mul_left _ hWc).trans h1
  refine lt_of_lt_of_le ?_ h2
  have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
    push_cast
    rw [Real.logb_pow]
    simp
  rw [hlog]
  push_cast
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h3 : (0 : ℝ) < 2 ^ k * k := by positivity
  nlinarith

/-- The query sequence `q(n) = 2^⌊(n-1)/2⌋ < 2^{n/2}` used to refute the conjecture. -/
def badQ (n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ ((n - 1) / 2)

lemma badQ_lt (n : ℕ) : (badQ n : ℝ) < 2 ^ ((n : ℝ) / 2) := by
  unfold badQ
  split_ifs with h
  · subst h; norm_num
  · push_cast
    rw [← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have : 2 * ((n - 1) / 2) < n := by omega
    have : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) < n := by exact_mod_cast this
    linarith

/-- For every constant `d` and every large `n` (even or odd), **every** set of `badQ n` elements
of `Z_2^n` violates the conjectured bound. -/
theorem every_set_badQ (d : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Finset (Bits n), Z.card = badQ n →
    d * ((badQ n : ℝ) * Real.logb 2 (badQ n)) < beta (badQ n) Z := by
  obtain ⟨a, ha⟩ := every_set 1 d
  obtain ⟨b, hb⟩ := every_set 2 d
  refine ⟨2 * a + 2 * b + 3, fun n hn => ?_⟩
  have hq : badQ n = 2 ^ ((n - 1) / 2) := by rw [badQ, ite_eq_right (by omega)]
  rw [hq]
  rcases (show n = 2 * ((n - 1) / 2) + 1 ∨ n = 2 * ((n - 1) / 2) + 2 by omega) with h | h
  · generalize (n - 1) / 2 = k at h
    subst h
    exact ha k (by omega)
  · generalize (n - 1) / 2 = k at h
    subst h
    exact hb k (by omega)

lemma badQ_le (n : ℕ) : badQ n ≤ 2 ^ n := by
  unfold badQ
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma card_Bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, ZMod.card]

/-- In the subset model the failure probability is *equal to one* for all large `n`. -/
theorem probSubset_badQ (d : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, probSubset n (badQ n) d = 1 := by
  obtain ⟨n₀, h⟩ := every_set_badQ d
  refine ⟨n₀, fun n hn => ?_⟩
  unfold probSubset
  rw [filter_true_of_mem fun Z hZ => h n hn Z (mem_powersetCard.1 hZ).2]
  apply div_self
  rw [card_powersetCard, card_univ, card_Bits]
  exact_mod_cast (Nat.choose_pos (badQ_le n)).ne'

/-- In the independent model the failure probability is at least `1/2` for all large `n`. -/
theorem probIID_badQ (d : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 / 2 ≤ probIID n (badQ n) d := by
  classical
  obtain ⟨n₀, h⟩ := every_set_badQ d
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  set q := badQ n with hq
  have hq2 : 2 * (q * q) ≤ 2 ^ n := by
    rw [hq, badQ, ite_eq_right (by omega), ← pow_add]
    calc 2 * 2 ^ ((n - 1) / 2 + (n - 1) / 2) = 2 ^ ((n - 1) / 2 + (n - 1) / 2 + 1) := by
          rw [pow_succ, mul_comm]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  set S := (univ : Finset (Fin q → Bits n)).filter fun z =>
      d * (q * Real.logb 2 q) < beta q (univ.image z) with hS
  have hinj : (univ.filter fun z : Fin q → Bits n => Function.Injective z).card
      = (2 ^ n).descFactorial q := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, card_Bits, Fintype.card_fin]
  have hsub : (univ.filter fun z : Fin q → Bits n => Function.Injective z) ⊆ S := by
    intro z hz
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    apply h n (by omega)
    rw [card_image_of_injective _ (mem_filter.1 hz).2, card_univ, Fintype.card_fin]
  have hSc : (2 ^ n).descFactorial q ≤ S.card := hinj ▸ card_le_card hsub
  have hqn : q ≤ 2 ^ n := badQ_le n
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hdf : ((2 : ℝ) ^ n) ^ q ≤ 2 * ((2 ^ n).descFactorial q : ℕ) := by
    have h1 : ((2 ^ n + 1 - q) ^ q : ℕ) ≤ (2 ^ n).descFactorial q :=
      Nat.pow_sub_le_descFactorial _ _
    have h2 : (((2 ^ n - q : ℕ) : ℝ)) ^ q ≤ ((2 ^ n).descFactorial q : ℕ) := by
      exact_mod_cast (Nat.pow_le_pow_left (by omega) q).trans h1
    have h3 : (((2 ^ n - q : ℕ) : ℝ)) = 2 ^ n * (1 + -((q : ℝ) / 2 ^ n)) := by
      rw [Nat.cast_sub hqn]; push_cast; field_simp; ring
    have hqq : (2 : ℝ) * (q * q) ≤ 2 ^ n := by exact_mod_cast hq2
    have hq1 : (q : ℝ) / 2 ^ n ≤ 1 := by
      rw [div_le_one hN]; exact_mod_cast hqn
    have h4 : 1 + (q : ℝ) * -((q : ℝ) / 2 ^ n) ≤ (1 + -((q : ℝ) / 2 ^ n)) ^ q :=
      one_add_mul_le_pow (by linarith) q
    have h5 : (q : ℝ) * ((q : ℝ) / 2 ^ n) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hN]; linarith
    rw [h3, mul_pow] at h2
    have h6 : (0 : ℝ) < ((2 : ℝ) ^ n) ^ q := by positivity
    nlinarith
  unfold probIID
  rw [card_univ, Fintype.card_fun, card_Bits, Fintype.card_fin]
  push_cast
  rw [le_div_iff₀ (by positivity)]
  have hSc' : (((2 ^ n).descFactorial q : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hSc
  have : (1 / 2 : ℝ) * (2 ^ n) ^ q ≤ S.card := by linarith
  exact this

lemma badQ_of_pos {n : ℕ} (h : n ≠ 0) : badQ n = 2 ^ ((n - 1) / 2) := by
  rw [badQ, ite_eq_right h]

lemma tendsto_badQ : Filter.Tendsto badQ Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b + 2, fun n hn => ?_⟩
  rw [badQ_of_pos (by omega)]
  have h1 : b ≤ (n - 1) / 2 := by omega
  exact h1.trans Nat.lt_two_pow_self.le

end SumCapture
