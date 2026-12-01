module

public import SumCapture.Cube

@[expose] public section

/-!
# The dense subspace theorem

Every set of `2^k` vectors in a space of dimension `2k + m` has at least `C k` members in a subspace of
dimension `k`, for every constant `C` and all large `k` (`dense_subspace_aux`).
-/

open Finset Module

namespace SumCapture

open Classical in
/-- One stage: grow a subspace `W` by `g + s` dimensions, gaining `2 ^ s * g` points of `Z`. -/
lemma stage (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Z : Finset V) (k p s g : ℕ) (hZ : 2 ^ k ≤ Z.card) (hpk : p < k)
    (W : Submodule (ZMod 2) V)
    (hT : ∀ V' : Submodule (ZMod 2) V, finrank (ZMod 2) V' ≤ finrank (ZMod 2) W + 1 →
      (Z.filter (· ∈ V')).card ≤ 2 ^ p)
    (b : ℕ) (hb : finrank (ZMod 2) V + p + 1 ≤ k + b + finrank (ZMod 2) W)
    (hg : g * 2 ^ (2 ^ s * (b + 1) + s) * 2 ^ finrank (ZMod 2) W ≤ 2 ^ finrank (ZMod 2) V) :
    ∃ U : Submodule (ZMod 2) V, finrank (ZMod 2) U ≤ finrank (ZMod 2) W + g + s ∧
      (Z.filter (· ∈ W)).card + 2 ^ s * g ≤ (Z.filter (· ∈ U)).card := by
  let _ : Fintype (V ⧸ W) := Fintype.ofFinite _
  set A0 : Finset (V ⧸ W) := Z.image W.mkQ with hA0
  set A := A0.erase 0 with hA
  have hD : finrank (ZMod 2) (V ⧸ W) + finrank (ZMod 2) W = finrank (ZMod 2) V :=
    Submodule.finrank_quotient_add_finrank W
  have hZ0 : Z.card ≤ 2 ^ p * A0.card := by
    apply card_le_mul_card_image
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    refine le_trans (card_le_card ?_) (hT (W ⊔ Submodule.span (ZMod 2) {x}) ?_)
    · intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      refine mem_filter.2 ⟨hz1, ?_⟩
      have : z - x ∈ W := (Submodule.Quotient.eq W).1 hz2
      have h2 : z = (z - x) + x := by abel
      rw [h2]
      exact add_mem (Submodule.mem_sup_left this)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    · have h1 := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span (ZMod 2) {x})
      have h2 : finrank (ZMod 2) (Submodule.span (ZMod 2) {x}) ≤ 1 := by
        have := finrank_span_finset_le_card (R := ZMod 2) ({x} : Finset V)
        rw [coe_singleton, card_singleton] at this
        exact this
      omega
  have hA01 : A0.card ≤ A.card + 1 := by
    have := pred_card_le_card_erase (s := A0) (a := 0)
    rw [← hA] at this
    omega
  have hAk : 2 ^ k ≤ A.card * 2 ^ (p + 1) := by
    have h1 : 2 ^ k ≤ 2 ^ p * (A.card + 1) :=
      (hZ.trans hZ0).trans (Nat.mul_le_mul_left _ hA01)
    have h2 : 2 ^ p * 2 ≤ 2 ^ k := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hpk
    rw [pow_succ]
    nlinarith
  have hdens : 2 ^ finrank (ZMod 2) (V ⧸ W) ≤ A.card * 2 ^ b := by
    have h1 : 2 ^ finrank (ZMod 2) (V ⧸ W) * 2 ^ (p + 1) ≤ (2 ^ k * 2 ^ b : ℕ) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ finrank (ZMod 2) (V ⧸ W) * 2 ^ (p + 1) ≤ A.card * 2 ^ b * 2 ^ (p + 1) := by
      calc _ ≤ 2 ^ k * 2 ^ b := h1
        _ ≤ (A.card * 2 ^ (p + 1)) * 2 ^ b := Nat.mul_le_mul_right _ hAk
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  have hg' : g * 2 ^ (2 ^ s * (b + 1) + s) ≤ 2 ^ finrank (ZMod 2) (V ⧸ W) := by
    rw [← hD, pow_add 2 (finrank (ZMod 2) (V ⧸ W))] at hg
    exact Nat.le_of_mul_le_mul_right hg (by positivity)
  obtain ⟨U1, hU1, hc⟩ := cube s (V ⧸ W) A b g (by simp [hA]) hdens hg'
  refine ⟨U1.comap W.mkQ, by rw [finrank_comap_mkQ]; omega, ?_⟩
  have hWU : W ≤ U1.comap W.mkQ := by
    intro x hx
    have h0 : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).2 hx
    rw [Submodule.mem_comap, h0]
    exact zero_mem _
  set S := (Z.filter (· ∈ U1.comap W.mkQ)).filter (· ∉ W) with hS
  have hSc : (A.filter (· ∈ U1)).card ≤ S.card := by
    refine le_trans (card_le_card ?_) (card_image_le (s := S) (f := W.mkQ))
    intro y hy
    obtain ⟨hyA, hyU⟩ := mem_filter.1 hy
    obtain ⟨hy0, hyA0⟩ := mem_erase.1 hyA
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hyA0
    refine mem_image.2 ⟨x, ?_, rfl⟩
    simp only [hS, mem_filter, Submodule.mem_comap]
    exact ⟨⟨hx, hyU⟩, fun h => hy0 ((Submodule.Quotient.mk_eq_zero W).2 h)⟩
  have hsplit : (Z.filter (· ∈ W)).card + S.card ≤ (Z.filter (· ∈ U1.comap W.mkQ)).card := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro x hx
      rcases mem_union.1 hx with h | h
      · exact mem_filter.2 ⟨(mem_filter.1 h).1, hWU (mem_filter.1 h).2⟩
      · exact (mem_filter.1 h).1
    · rw [disjoint_left]
      intro x h1 h2
      exact (mem_filter.1 h2).2 (mem_filter.1 h1).2
  omega

open Classical in
/-- Iterating the stages through the scales `2 ^ (N - i) * u`. -/
lemma scales (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Z : Finset V) (k m p u N : ℕ) (hZ : 2 ^ k ≤ Z.card)
    (hV : finrank (ZMod 2) V = 2 * k + m)
    (hu : 2 ^ (N + 1) * u ≤ k) (hu1 : 1 ≤ u) (huN : N ≤ u) (hkp : k ≤ 2 ^ p)
    (hbig : 2 * (p + 2 ^ N * (m + p + 2) + N) ≤ k)
    (hT : ∀ V' : Submodule (ZMod 2) V, finrank (ZMod 2) V' ≤ k →
      (Z.filter (· ∈ V')).card ≤ 2 ^ p) :
    ∀ i ≤ N, ∃ W : Submodule (ZMod 2) V, finrank (ZMod 2) W + 2 ^ (N - i) * u = k ∧
      i * (2 ^ N * u) ≤ 2 * (Z.filter (· ∈ W)).card + 2 * (i * (N * 2 ^ N)) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h1 : 2 ^ N * u ≤ k := by rw [pow_succ] at hu; nlinarith
    obtain ⟨W, -, hW⟩ := enlarge (⊥ : Submodule (ZMod 2) V) (k - 2 ^ N * u) (by simp)
      (by rw [hV]; omega)
    exact ⟨W, by rw [hW, Nat.sub_zero]; omega, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨W, hW, hWc⟩ := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, N = i + 1 + j := ⟨N - (i + 1), by omega⟩
    have hNi : N - i = j + 1 := by omega
    have hNi1 : N - (i + 1) = j := by omega
    rw [hNi] at hW
    rw [hNi1]
    have hju : u ≤ 2 ^ j * u := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨g, hg⟩ : ∃ g, 2 ^ j * u = g + i := ⟨2 ^ j * u - i, by omega⟩
    have hR : 2 ^ (j + 1) * u = 2 * (g + i) := by rw [← hg]; ring
    have hNu : 2 ^ i * (2 ^ (j + 1) * u) = 2 ^ N * u := by rw [hj]; ring
    have hNk : 2 * (2 ^ N * u) ≤ k := by
      calc 2 * (2 ^ N * u) = 2 ^ (N + 1) * u := by ring
        _ ≤ k := hu
    have h2i : 2 ^ i ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨U, hU, hUc⟩ := stage V Z k p i g hZ (by omega) W
      (fun V' hV' => hT V' (by omega)) (m + p + 1 + 2 ^ (j + 1) * u)
      (by rw [hV]; omega)
      (by
        rw [hV]
        have hgk : g ≤ 2 ^ p := le_trans (by omega) hkp
        have e1 : 2 ^ i * (m + p + 1 + 2 ^ (j + 1) * u + 1)
            = 2 ^ i * (m + p + 2) + 2 ^ N * u := by
          rw [← hNu]; ring
        have e2 : 2 ^ i * (m + p + 2) ≤ 2 ^ N * (m + p + 2) := Nat.mul_le_mul_right _ h2i
        calc g * 2 ^ (2 ^ i * (m + p + 1 + 2 ^ (j + 1) * u + 1) + i) * 2 ^ finrank (ZMod 2) W
            ≤ 2 ^ p * 2 ^ (2 ^ i * (m + p + 1 + 2 ^ (j + 1) * u + 1) + i)
                * 2 ^ finrank (ZMod 2) W :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hgk)
          _ = 2 ^ (p + (2 ^ i * (m + p + 1 + 2 ^ (j + 1) * u + 1) + i)
                + finrank (ZMod 2) W) := by rw [pow_add 2 (p + _), pow_add 2 p]
          _ ≤ 2 ^ (2 * k + m) := Nat.pow_le_pow_right (by norm_num) (by rw [e1]; omega))
    obtain ⟨W', hWW', hW'⟩ := enlarge U (k - 2 ^ j * u) (by omega) (by rw [hV]; omega)
    refine ⟨W', by omega, ?_⟩
    have hmono : (Z.filter (· ∈ U)).card ≤ (Z.filter (· ∈ W')).card := by
      apply card_le_card
      intro x hx
      exact mem_filter.2 ⟨(mem_filter.1 hx).1, hWW' (mem_filter.1 hx).2⟩
    have hgain : 2 ^ N * u = 2 * (2 ^ i * g) + 2 * (2 ^ i * i) := by
      rw [← hNu, hR]; ring
    have hii : 2 ^ i * i ≤ N * 2 ^ N := by
      rw [mul_comm]; exact Nat.mul_le_mul (by omega) h2i
    have x1 : (i + 1) * (2 ^ N * u) = i * (2 ^ N * u) + 2 ^ N * u := by ring
    have x2 : (i + 1) * (N * 2 ^ N) = i * (N * 2 ^ N) + N * 2 ^ N := by ring
    rw [x1, x2]
    omega

open Classical in
/-- **Dense subspace theorem.**  For all constants `C, m` and all large `k`, *every* set of at
least `2 ^ k` vectors in a `ZMod 2`-space of dimension `2 k + m` has at least `C * k` members in
some subspace of dimension `k`. -/
theorem dense_subspace_aux (C m : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type) [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V], finrank (ZMod 2) V = 2 * k + m →
    ∀ Z : Finset V, 2 ^ k ≤ Z.card →
    ∃ W : Submodule (ZMod 2) V, finrank (ZMod 2) W = k ∧
      C * k ≤ (Z.filter (· ∈ W)).card := by
  set N := 8 * (C + 1) with hN
  set M := 2 ^ N with hM
  set L := 8 * (M + 1) with hL
  have hMpos : 1 ≤ M := Nat.one_le_two_pow
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ∀ j ≥ j₀, (C + 1) * (L * (j + 1)) ≤ 2 ^ j := by
    have h1 : Filter.Tendsto (fun j : ℕ => (j : ℝ) ^ 1 / 2 ^ j) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have hc : (0 : ℝ) < 1 / (2 * ((C + 1) * L)) := by
      have : (0 : ℝ) < L := by
        have : 0 < L := by omega
        exact_mod_cast this
      positivity
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hc))
    refine ⟨a + 1, fun j hj => ?_⟩
    have h2 := ha j (by omega)
    have hLr : (0 : ℝ) < L := by
      have : 0 < L := by omega
      exact_mod_cast this
    rw [pow_one, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h2
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have h3 : ((C : ℝ) + 1) * (L * (j + 1)) ≤ 2 ^ j := by
      have : ((C : ℝ) + 1) * (L * (j + 1)) ≤ j * (2 * ((C + 1) * L)) := by
        have h5 : (0 : ℝ) ≤ ((C : ℝ) + 1) * L := by positivity
        nlinarith
      linarith
    exact_mod_cast h3
  refine ⟨L * (j₀ + 1) + 8 * (M * (m + 2) + N) + 2 * M * (N + 1) + 8 * (N * N * M + N * M)
    + 8 * M * N, ?_⟩
  intro k hk V _ _ _ hV Z hZ
  set p := k / L with hp
  have hLpos : 0 < L := by omega
  have hpL : L * p ≤ k := Nat.mul_div_le k L
  have hkL : k < L * (p + 1) := Nat.lt_mul_div_succ k hLpos
  have hpj : j₀ ≤ p := by
    rw [hp, Nat.le_div_iff_mul_le hLpos]
    nlinarith
  have hCk : (C + 1) * k ≤ 2 ^ p :=
    (Nat.mul_le_mul_left _ hkL.le).trans (hj₀ p hpj)
  by_contra hcon
  push Not at hcon
  have hT : ∀ V' : Submodule (ZMod 2) V, finrank (ZMod 2) V' ≤ k →
      (Z.filter (· ∈ V')).card < C * k := by
    intro V' hV'
    obtain ⟨W', h1, h2⟩ := enlarge V' k hV' (by rw [hV]; omega)
    refine lt_of_le_of_lt (card_le_card ?_) (hcon W' h2)
    intro x hx
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, h1 (mem_filter.1 hx).2⟩
  set u := k / (2 * M) with hu
  have huk : 2 * M * u ≤ k := Nat.mul_div_le k (2 * M)
  have huk' : k < 2 * M * (u + 1) := Nat.lt_mul_div_succ k (by omega)
  have huN : N + 1 ≤ u := by
    rw [hu, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  obtain ⟨W, hW, hWc⟩ := scales V Z k m p u N hZ hV
    (by rw [pow_succ, ← hM]; linarith) (by omega) (by omega)
    (by nlinarith)
    (by
      rw [← hM]
      have h1 : 8 * ((M + 1) * p) ≤ k := by rw [hL] at hpL; linarith
      have h2 : 8 * (M * (m + 2) + N) ≤ k := by omega
      have h3 : 2 * (p + M * (m + p + 2) + N)
          = 2 * ((M + 1) * p) + 2 * (M * (m + 2) + N) := by ring
      rw [h3]; omega)
    (fun V' hV' => by
      have := hT V' hV'
      nlinarith) N le_rfl
  have hfin := hT W (by omega)
  rw [← hM] at hWc
  -- N * (M u) ≤ 2 |Z ∩ W| + 2 N (N M)
  have h1 : 8 * (C + 1) * (M * u) ≤ 2 * (Z.filter (· ∈ W)).card + 2 * (N * (N * M)) := by
    rw [← hN]; exact hWc
  have h2 : (C + 1) * k ≤ (C + 1) * (2 * M * (u + 1)) := Nat.mul_le_mul_left _ huk'.le
  have h3 : 8 * (N * N * M + N * M) ≤ k := by omega
  have h4 : N * M = 8 * ((C + 1) * M) := by rw [hN]; ring
  nlinarith

end SumCapture
