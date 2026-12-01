module

public import SumCapture.Linear

@[expose] public section

/-!
# The popular difference and the cube lemma

A dense set that avoids `0` has many elements in some subspace of small dimension (`cube`).
-/

open Finset Module

namespace SumCapture

open Classical in
/-- Popular-difference step. -/
lemma popular (Q : Type) [AddCommGroup Q] [Module (ZMod 2) Q] [Fintype Q] (A : Finset Q)
    (h : 2 ≤ A.card) :
    ∃ c : Q, c ≠ 0 ∧ A.card * (A.card - 1)
      ≤ 2 ^ finrank (ZMod 2) Q * (A.filter fun a => a + c ∈ A).card := by
  have hX : A.offDiag.card = A.card * (A.card - 1) := by
    rw [offDiag_card, Nat.mul_sub, mul_one]
  have hpos : 0 < A.card * (A.card - 1) := Nat.mul_pos (by omega) (by omega)
  have hsum : A.offDiag.card
      = ∑ c : Q, (A.offDiag.filter fun p => p.1 + p.2 = c).card :=
    card_eq_sum_card_fiberwise (f := fun p : Q × Q => p.1 + p.2) (t := univ) (by simp)
  have hex : ∃ c ∈ (univ : Finset Q), A.offDiag.card
      ≤ 2 ^ finrank (ZMod 2) Q * (A.offDiag.filter fun p => p.1 + p.2 = c).card := by
    apply exists_le_of_sum_le univ_nonempty
    rw [← mul_sum, ← hsum, sum_const, card_univ, card_two, smul_eq_mul]
  obtain ⟨c, -, hc⟩ := hex
  have hne : (A.offDiag.filter fun p => p.1 + p.2 = c).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    rw [he, hX, card_empty, mul_zero] at hc
    omega
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    obtain ⟨p, hp⟩ := hne
    simp only [mem_filter, mem_offDiag] at hp
    apply hp.1.2.2
    have h3 := congrArg (· + p.2) hp.2
    simpa [add_assoc, add_self'] using h3
  · rw [← hX]
    refine hc.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      simp only [coe_filter, mem_offDiag, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨hp.1.1, ?_⟩
      rw [← hp.2, ← add_assoc, add_self', zero_add]
      exact hp.1.2.1
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hp' he
      subst he
      have := add_left_cancel (hp.2.trans hp'.2.symm)
      simp [this]

open Classical in
lemma cube (s : ℕ) : ∀ (Q : Type) [AddCommGroup Q] [Module (ZMod 2) Q] [Fintype Q]
    (A : Finset Q) (b g : ℕ), (0 : Q) ∉ A →
    2 ^ finrank (ZMod 2) Q ≤ A.card * 2 ^ b →
    g * 2 ^ (2 ^ s * (b + 1) + s) ≤ 2 ^ finrank (ZMod 2) Q →
    ∃ U : Submodule (ZMod 2) Q, finrank (ZMod 2) U ≤ g + s ∧
      2 ^ s * g ≤ (A.filter (· ∈ U)).card := by
  induction s with
  | zero =>
    intro Q _ _ _ A b g h0 hd hg
    have hgA : g ≤ A.card := by
      have h1 : g * 2 ^ (b + 1) ≤ A.card * 2 ^ b := by
        simpa using hg.trans hd
      have h2 : 0 < 2 ^ b := by positivity
      rw [pow_succ] at h1
      nlinarith
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hgA
    refine ⟨Submodule.span (ZMod 2) (S : Set Q), ?_, ?_⟩
    · have := finrank_span_finset_le_card (R := ZMod 2) S
      simp only [Set.finrank] at this
      omega
    · rw [pow_zero, one_mul, ← hcard]
      apply card_le_card
      intro x hx
      exact mem_filter.2 ⟨hS hx, Submodule.subset_span hx⟩
  | succ s ih =>
    intro Q _ _ _ A b g h0 hd hg
    rcases Nat.eq_zero_or_pos g with rfl | hgpos
    · exact ⟨⊥, by simp, by simp⟩
    have hA2 : 2 ≤ A.card := by
      have h1 : 2 ^ (b + 1) ≤ 2 ^ (2 ^ (s + 1) * (b + 1) + (s + 1)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
        nlinarith
      have h2 : 2 ^ (b + 1) ≤ A.card * 2 ^ b := by
        calc 2 ^ (b + 1) ≤ 2 ^ (2 ^ (s + 1) * (b + 1) + (s + 1)) := h1
          _ ≤ g * 2 ^ (2 ^ (s + 1) * (b + 1) + (s + 1)) := Nat.le_mul_of_pos_left _ hgpos
          _ ≤ _ := hg.trans hd
      have h3 : 0 < 2 ^ b := by positivity
      rw [pow_succ] at h2
      nlinarith
    obtain ⟨c, hc0, hc⟩ := popular Q A hA2
    set B := A.filter fun a => a + c ∈ A with hB
    set L := Submodule.span (ZMod 2) {c} with hL
    have hLr : finrank (ZMod 2) L = 1 := finrank_span_singleton hc0
    let _ : Fintype (Q ⧸ L) := Fintype.ofFinite _
    set A1 : Finset (Q ⧸ L) := B.image L.mkQ with hA1
    have hmk : ∀ x y : Q, L.mkQ x = L.mkQ y → x = y ∨ x = y + c := by
      intro x y hxy
      have : x - y ∈ L := (Submodule.Quotient.eq L).1 hxy
      rcases mem_span_one this with h | h
      · left; exact sub_eq_zero.1 h
      · right; rw [← h]; abel
    have hD : finrank (ZMod 2) (Q ⧸ L) + 1 = finrank (ZMod 2) Q := by
      rw [← hLr]; exact Submodule.finrank_quotient_add_finrank L
    have hB2 : B.card ≤ 2 * A1.card := by
      apply card_le_mul_card_image
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      calc (B.filter fun a => L.mkQ a = L.mkQ x).card ≤ ({x, x + c} : Finset Q).card := by
            apply card_le_card
            intro z hz
            rcases hmk z x (mem_filter.1 hz).2 with h | h <;> simp [h]
        _ ≤ 2 := card_le_two
    have hdens : 2 ^ finrank (ZMod 2) (Q ⧸ L) ≤ A1.card * 2 ^ (2 * b + 1) := by
      set D := finrank (ZMod 2) (Q ⧸ L)
      rw [← hD] at hc hd
      have e1 : A.card * A.card ≤ 2 * (A.card * (A.card - 1)) := by
        obtain ⟨t, ht⟩ : ∃ t, A.card = t + 2 := ⟨A.card - 2, by omega⟩
        rw [ht, show t + 2 - 1 = t + 1 from rfl]
        nlinarith
      have e2 : A.card * A.card ≤ 4 * (2 ^ (D + 1) * A1.card) := by
        have := Nat.mul_le_mul_left (2 ^ (D + 1)) hB2
        nlinarith
      have e3 : 2 ^ (D + 1) * 2 ^ (D + 1) ≤ (A.card * A.card) * (2 ^ b * 2 ^ b) := by
        calc _ ≤ (A.card * 2 ^ b) * (A.card * 2 ^ b) := Nat.mul_le_mul hd hd
          _ = _ := by ring
      have e4 : 2 ^ (D + 1) * 2 ^ (D + 1)
          ≤ 2 ^ (D + 1) * (4 * A1.card * (2 ^ b * 2 ^ b)) := by
        calc _ ≤ (A.card * A.card) * (2 ^ b * 2 ^ b) := e3
          _ ≤ (4 * (2 ^ (D + 1) * A1.card)) * (2 ^ b * 2 ^ b) := Nat.mul_le_mul_right _ e2
          _ = _ := by ring
      have e5 := Nat.le_of_mul_le_mul_left e4 (by positivity)
      have e6 : (2 : ℕ) ^ (2 * b + 1) = 2 * (2 ^ b * 2 ^ b) := by ring
      rw [e6]
      rw [pow_succ] at e5
      nlinarith
    have h01 : (0 : Q ⧸ L) ∉ A1 := by
      intro h
      obtain ⟨x, hx, hx0⟩ := mem_image.1 h
      have hxL : x ∈ L := (Submodule.Quotient.mk_eq_zero L).1 hx0
      obtain ⟨hxA, hxc⟩ := mem_filter.1 hx
      rcases mem_span_one hxL with h | h
      · exact h0 (h ▸ hxA)
      · rw [h, add_self'] at hxc
        exact h0 hxc
    have hg1 : g * 2 ^ (2 ^ s * (2 * b + 1 + 1) + s) ≤ 2 ^ finrank (ZMod 2) (Q ⧸ L) := by
      rw [← hD] at hg
      have e : 2 ^ (s + 1) * (b + 1) + (s + 1) = (2 ^ s * (2 * b + 1 + 1) + s) + 1 := by ring
      rw [e, pow_succ, pow_succ, ← mul_assoc] at hg
      exact Nat.le_of_mul_le_mul_right hg (by norm_num)
    obtain ⟨U1, hU1, hU1c⟩ := ih (Q ⧸ L) A1 (2 * b + 1) g h01 hdens hg1
    refine ⟨U1.comap L.mkQ, ?_, ?_⟩
    · rw [finrank_comap_mkQ, hLr]; omega
    · set S := (A.filter (· ∈ U1.comap L.mkQ)).filter (fun x => L.mkQ x ∈ A1) with hS
      have hfib := card_eq_sum_card_fiberwise (f := L.mkQ) (s := S)
        (t := A1.filter (· ∈ U1)) (by
          intro x hx
          simp only [hS, mem_coe, mem_filter, Submodule.mem_comap] at hx
          simp only [mem_coe, mem_filter]
          exact ⟨hx.2, hx.1.2⟩)
      have hge : (A1.filter (· ∈ U1)).card * 2 ≤ S.card := by
        rw [hfib]
        have := card_nsmul_le_sum (A1.filter (· ∈ U1))
          (fun y => (S.filter fun x => L.mkQ x = y).card) 2 (by
            intro y hy
            obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
            obtain ⟨x, hx, rfl⟩ := mem_image.1 hy1
            obtain ⟨hxA, hxc⟩ := mem_filter.1 hx
            have hcL : L.mkQ c = 0 :=
              (Submodule.Quotient.mk_eq_zero L).2 (Submodule.mem_span_singleton_self c)
            have hxc' : L.mkQ (x + c) = L.mkQ x := by rw [map_add, hcL, add_zero]
            have hpair : ({x, x + c} : Finset Q) ⊆ S.filter fun z => L.mkQ z = L.mkQ x := by
              intro z hz
              rw [mem_insert, mem_singleton] at hz
              simp only [hS, mem_filter, Submodule.mem_comap]
              rcases hz with rfl | rfl
              · exact ⟨⟨⟨hxA, hy2⟩, hy1⟩, rfl⟩
              · rw [hxc']; exact ⟨⟨⟨hxc, hy2⟩, hy1⟩, rfl⟩
            calc 2 = ({x, x + c} : Finset Q).card := by
                  rw [card_pair]; intro he; exact hc0 (by simpa using he.symm)
              _ ≤ _ := card_le_card hpair)
        simpa using this
      have hSle : S.card ≤ (A.filter (· ∈ U1.comap L.mkQ)).card := card_le_card (filter_subset _ _)
      calc 2 ^ (s + 1) * g = (2 ^ s * g) * 2 := by ring
        _ ≤ _ := (Nat.mul_le_mul_right 2 hU1c).trans (hge.trans hSle)

end SumCapture
