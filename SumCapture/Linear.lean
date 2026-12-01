module

public import Mathlib

@[expose] public section

/-!
# Finite vector spaces over the field with two elements
-/

open Finset Module

namespace SumCapture

section algebra
variable {Q : Type} [AddCommGroup Q] [Module (ZMod 2) Q]

lemma add_self' (x : Q) : x + x = 0 := by
  have : (2 : ZMod 2) • x = 0 := by
    rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rwa [two_smul] at this

lemma mem_span_one {c x : Q} (h : x ∈ Submodule.span (ZMod 2) {c}) : x = 0 ∨ x = c := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  fin_cases a
  · left; exact zero_smul _ _
  · right; exact one_smul _ _

variable [Fintype Q]

/-- A finite `ZMod 2`-space has `2 ^ finrank` elements. -/
lemma card_two : Fintype.card Q = 2 ^ finrank (ZMod 2) Q := by
  have := Module.card_eq_pow_finrank (K := ZMod 2) (V := Q)
  simpa [ZMod.card] using this

lemma finrank_comap_mkQ (W : Submodule (ZMod 2) Q) (U : Submodule (ZMod 2) (Q ⧸ W)) :
    finrank (ZMod 2) (U.comap W.mkQ) = finrank (ZMod 2) U + finrank (ZMod 2) W := by
  have hle : W ≤ U.comap W.mkQ := by
    intro x hx
    simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero W).2 hx]
  have h := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict (U.comap W.mkQ))
  have h1 : LinearMap.range (W.mkQ.domRestrict (U.comap W.mkQ)) = U := by
    rw [LinearMap.range_domRestrict]
    exact Submodule.map_comap_eq_of_surjective W.mkQ_surjective U
  have h2 : LinearMap.ker (W.mkQ.domRestrict (U.comap W.mkQ))
      = W.comap (U.comap W.mkQ).subtype := by
    ext x
    simp [LinearMap.mem_ker, Submodule.mem_comap]
  rw [h1, h2, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  exact h.symm

/-- Subspaces can be enlarged to any intermediate dimension. -/
lemma enlarge (W : Submodule (ZMod 2) Q) (d : ℕ) (h1 : finrank (ZMod 2) W ≤ d)
    (h2 : d ≤ finrank (ZMod 2) Q) :
    ∃ W' : Submodule (ZMod 2) Q, W ≤ W' ∧ finrank (ZMod 2) W' = d := by
  induction d, h1 using Nat.le_induction with
  | base => exact ⟨W, le_rfl, rfl⟩
  | succ d _ ih =>
    obtain ⟨W', hW, hd⟩ := ih (by omega)
    have hne : W' ≠ ⊤ := by
      rintro rfl
      rw [finrank_top] at hd
      omega
    obtain ⟨x, hx⟩ : ∃ x, x ∉ W' := by
      by_contra hcon
      push Not at hcon
      exact hne (eq_top_iff.2 fun x _ => hcon x)
    refine ⟨W' ⊔ Submodule.span (ZMod 2) {x}, hW.trans le_sup_left, ?_⟩
    have hlt : W' < W' ⊔ Submodule.span (ZMod 2) {x} :=
      lt_of_le_of_ne le_sup_left fun he => hx (by
        rw [he]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    have a := Submodule.finrank_lt_finrank_of_lt hlt
    have b := Submodule.finrank_add_le_finrank_add_finrank W' (Submodule.span (ZMod 2) {x})
    have c : finrank (ZMod 2) (Submodule.span (ZMod 2) {x}) ≤ 1 := by
      have := finrank_span_finset_le_card (R := ZMod 2) ({x} : Finset Q)
      rw [coe_singleton, card_singleton] at this
      exact this
    omega

end algebra

end SumCapture
