/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Unbounded Violation of Cazenave's Laplacian Energy–Independence Number Conjecture

This module proves unconditionally that the deficit
$$\operatorname{LE}(G) - 2(n - \alpha(G))$$
is **unbounded below** (`→ -∞`) over finite connected simple graphs `G`.

For integers `k ≥ 1` and `t ≥ 7`, define `H_{k, t}` on `n = k * (6 * t - 3)` vertices by taking
`k` disjoint copies of `K_{3t-3} — (K_{3t} - t · P_3)` and linking the first vertex of block `j`
(`j ≥ 1`) to vertex `0` of block `0` (star of bridges). Then:
1. `H_{k, t}` is connected and simple;
2. `α(H_{k, t}) = 3 * k`;
3. `2 * m = k * (18 * t^2 - 28 * t + 16) - 2`, so `d̄(H_{k, t}) ≤ 3 * t - 3`;
4. On the codimension-`2 * k` subspace where every `L_j` and every `R_j` sums to zero,
   `xᵀ L x ≥ (3 * t - 3) ‖x‖² ≥ d̄ ‖x‖²`;
5. By a general codimension-`r` spectral bound (`LE(G) < 2 * r * d̄`), we obtain
   `LE(H_{k, t}) - 2 * (n - α(H_{k, t})) < -((4 * k * (t - 7) + 8) / (6 * t - 3))`.
6. Consequently, for every real `M`, there exists a connected simple graph `G` with
   `LE(G) - 2 * (n - α(G)) < -M`.

Zero floating-point arithmetic, zero Sturm sequences, and zero `native_decide` are used.
-/

@[expose] public section

namespace LaplacianEnergyUnbounded

open SimpleGraph Matrix Finset

variable {n : ℕ}

/-- Average degree `d̄(G) = (∑ v, deg v) / n = 2m / n`. -/
noncomputable def avgDegree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (∑ v : Fin n, (G.degree v : ℝ)) / (n : ℝ)

/-- Laplacian energy `LE(G) = ∑ i, |μ_i(L(G)) - d̄(G)|`. -/
noncomputable def laplacianEnergy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  ∑ i : Fin n, |hH.eigenvalues i - avgDegree G|

/-- Predicate: `S` is an independent set of `G`. -/
def IsIndepSet (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v

/-- Independence number `α(G) = max { |S| : S independent }`. -/
noncomputable def indepNumber (G : SimpleGraph (Fin n)) : ℕ :=
  open Classical in
  (Finset.univ.powerset.filter (IsIndepSet G)).sup Finset.card

section SpectralCodimR

private lemma exists_nonzero_in_ker_of_lt {r s : ℕ} (hrs : r < s)
    (T : (Fin s → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    ∃ c : Fin s → ℝ, c ≠ 0 ∧ T c = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    exact h c hne hc
  have hle : Module.finrank ℝ (Fin s → ℝ) ≤ Module.finrank ℝ (Fin r → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hle
  omega

private lemma dotProduct_eigvec_self {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    (fun k => hA.eigenvectorBasis i k) ⬝ᵥ (fun k => hA.eigenvectorBasis i k) = 1 := by
  have h := hA.eigenvectorBasis.orthonormal.1 i
  have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq

private lemma dotProduct_eigvec_ne {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {i j : Fin n} (hne : i ≠ j) :
    (fun k => hA.eigenvectorBasis i k) ⬝ᵥ (fun k => hA.eigenvectorBasis j k) = 0 := by
  have h : @inner ℝ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis j) = 0 :=
    hA.eigenvectorBasis.orthonormal.2 hne
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct, mul_comm] using h

/-- **General Codimension-`r` Spectral Upper Bound**:
    if `G` is connected (`2 ≤ n`, `2 ≤ r`) and `xᵀ L x ≥ d̄(G) ‖x‖²` on `ker T` for a
    `T : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)`, then `LE(G) < 2 * r * d̄(G)`. -/
theorem laplacianEnergy_lt_two_mul_codim_mul_avgDegree
    (hn : 2 ≤ n) {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hquad : ∀ x : Fin n → ℝ, T x = 0 →
      avgDegree G * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) :
    laplacianEnergy G < 2 * (r : ℝ) * avgDegree G := by
  let L := G.lapMatrix ℝ
  have hH : L.IsHermitian := G.isHermitian_lapMatrix (R := ℝ)
  let μ : Fin n → ℝ := hH.eigenvalues
  let dbar : ℝ := avgDegree G
  let ev : Fin n → (Fin n → ℝ) := fun i k => hH.eigenvectorBasis i k
  have htrace : ∑ i : Fin n, μ i = (n : ℝ) * dbar := by
    have ht1 : L.trace = ∑ i : Fin n, μ i := hH.trace_eq_sum_eigenvalues
    have ht2 : L.trace = ∑ v : Fin n, (G.degree v : ℝ) := by
      rw [Matrix.trace]
      apply Finset.sum_congr rfl; intro v _
      simp [L, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [dbar]; unfold avgDegree
    rw [← ht1, ht2]; field_simp [hn_ne]
  have hdbar_pos : 0 < dbar := by
    have h0 : ∃ w : Fin n, 0 < G.degree w := by
      let v0 : Fin n := ⟨0, by omega⟩
      let v1 : Fin n := ⟨1, by omega⟩
      have hne01 : v0 ≠ v1 := fun h => by
        have := congr_arg Fin.val h; dsimp [v0, v1] at this; omega
      have hreach : ∀ a b : Fin n, a ≠ b → ∃ w : Fin n, G.Adj a w := fun a b hab => by
        obtain ⟨p⟩ := hconn.preconnected a b
        cases p with
        | nil => exact absurd rfl hab
        | cons hadj _ => exact ⟨_, hadj⟩
      obtain ⟨w, hadj⟩ := hreach v0 v1 hne01
      exact ⟨v0, Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v0 w).mpr hadj⟩⟩
    obtain ⟨w, hw⟩ := h0
    have hsum_pos : 0 < ∑ v : Fin n, (G.degree v : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr hw)
        (Finset.single_le_sum (f := fun v => (G.degree v : ℝ))
          (fun v _ => Nat.cast_nonneg _) (Finset.mem_univ w))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hsum_pos hn_pos
  have hsum_zero : ∑ i : Fin n, (μ i - dbar) = 0 := by
    rw [Finset.sum_sub_distrib, htrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  let S : Finset (Fin n) := Finset.univ.filter fun i => μ i < dbar
  have hle_eq : laplacianEnergy G = 2 * ∑ i ∈ S, (dbar - μ i) := by
    change ∑ i : Fin n, |μ i - dbar| = 2 * ∑ i ∈ S, (dbar - μ i)
    have hneg_sum : ∑ i ∈ S, (μ i - dbar) + ∑ i ∈ Sᶜ, (μ i - dbar) = 0 := by
      rw [Finset.sum_add_sum_compl, hsum_zero]
    have habs_split : ∑ i : Fin n, |μ i - dbar| =
        ∑ i ∈ S, |μ i - dbar| + ∑ i ∈ Sᶜ, |μ i - dbar| :=
      (Finset.sum_add_sum_compl S _).symm
    have h1 : ∑ i ∈ S, |μ i - dbar| = ∑ i ∈ S, (dbar - μ i) := by
      apply Finset.sum_congr rfl; intro i hi
      have hlt : μ i < dbar := (Finset.mem_filter.mp hi).2
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have h2 : ∑ i ∈ Sᶜ, |μ i - dbar| = ∑ i ∈ Sᶜ, (μ i - dbar) := by
      apply Finset.sum_congr rfl; intro i hi
      have hge : dbar ≤ μ i := not_lt.mp fun hlt =>
        (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have h3 : ∑ i ∈ S, (μ i - dbar) = -∑ i ∈ S, (dbar - μ i) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    linarith
  have heig_mul : ∀ i : Fin n, L *ᵥ ev i = μ i • ev i := fun i =>
    hH.mulVec_eigenvectorBasis i
  have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := fun i => by
    have hq := G.lapMatrix_toLinearMap₂' ℝ (ev i)
    rw [Matrix.toLinearMap₂'_apply', heig_mul i, dotProduct_smul, dotProduct_eigvec_self hH i,
      smul_eq_mul, mul_one] at hq
    rw [hq]
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by split_ifs <;> positivity
  have hzero_const : ∀ i : Fin n, μ i = 0 → ∀ u v : Fin n, ev i u = ev i v := by
    intro i hi u v
    have hq := G.lapMatrix_toLinearMap₂' ℝ (ev i)
    rw [Matrix.toLinearMap₂'_apply', heig_mul i, hi, zero_smul, dotProduct_zero] at hq
    have hsum0 : ∑ a : Fin n, ∑ b : Fin n,
        (if G.Adj a b then (ev i a - ev i b) ^ 2 else 0) = 0 := by linarith
    have hadj_eq : ∀ a b : Fin n, G.Adj a b → ev i a = ev i b := by
      intro a b hab
      have hterm0 : ∑ b' : Fin n, (if G.Adj a b' then (ev i a - ev i b') ^ 2 else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
          Finset.sum_nonneg fun y _ => by split_ifs <;> positivity).mp hsum0 a (Finset.mem_univ a)
      have hb0 : (if G.Adj a b then (ev i a - ev i b) ^ 2 else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by split_ifs <;> positivity).mp
          hterm0 b (Finset.mem_univ b)
      simp only [hab, ite_true] at hb0
      linarith [sq_eq_zero_iff.mp hb0]
    obtain ⟨p⟩ := hconn.preconnected u v
    induction p with
    | nil => rfl
    | cons h1 _ ih => exact (hadj_eq _ _ h1).trans ih
  have hzero_unique : ∀ i j : Fin n, μ i = 0 → μ j = 0 → i = j := by
    intro i j hi hj
    by_contra hne
    have horth := dotProduct_eigvec_ne hH hne
    have hnorm := dotProduct_eigvec_self hH i
    let v0 : Fin n := ⟨0, by omega⟩
    have hci : ∀ k : Fin n, ev i k = ev i v0 := fun k => hzero_const i hi k v0
    have hcj : ∀ k : Fin n, ev j k = ev j v0 := fun k => hzero_const j hj k v0
    change ∑ k : Fin n, ev i k * ev j k = 0 at horth
    change ∑ k : Fin n, ev i k * ev i k = 1 at hnorm
    simp_rw [hci, hcj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at horth hnorm
    have h1 : ev i v0 ≠ 0 := fun hz => by rw [hz, mul_zero, mul_zero] at hnorm; norm_num at hnorm
    have h2 : ev j v0 ≠ 0 := fun hz => by
      have hjnorm := dotProduct_eigvec_self hH j
      change ∑ k : Fin n, ev j k * ev j k = 1 at hjnorm
      simp_rw [hcj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hjnorm
      rw [hz, mul_zero, mul_zero] at hjnorm; norm_num at hjnorm
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (n : ℝ) * (ev i v0 * ev j v0) = 0 := horth
    rcases mul_eq_zero.mp this with hn0 | hij0
    · exact hn_ne hn0
    · rcases mul_eq_zero.mp hij0 with hiz | hjz
      · exact h1 hiz
      · exact h2 hjz
  have hS_card : S.card ≤ r := by
    by_contra hgt
    push Not at hgt
    have hrs : r < S.card := hgt
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let M : (Fin S.card → ℝ) →ₗ[ℝ] (Fin r → ℝ) := {
      toFun := fun c => T (∑ j : Fin S.card, c j • ev (e j).val)
      map_add' := fun c1 c2 => by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul,
          ← Finset.smul_sum, map_smul]
    }
    obtain ⟨c, hcne, hMc⟩ := exists_nonzero_in_ker_of_lt hrs M
    let x : Fin n → ℝ := ∑ j : Fin S.card, c j • ev (e j).val
    have hTx : T x = 0 := hMc
    have hq_ge : dbar * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L *ᵥ x) := hquad x hTx
    have hdot_xx : x ⬝ᵥ x = ∑ j : Fin S.card, c j ^ 2 := by
      change (∑ j : Fin S.card, c j • ev (e j).val) ⬝ᵥ
          (∑ k : Fin S.card, c k • ev (e k).val) = _
      simp_rw [dotProduct_sum, sum_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single j]
      · rw [dotProduct_eigvec_self hH (e j).val]; ring
      · intro k _ hkj
        have hne : (e k).val ≠ (e j).val := fun h => hkj (e.injective (Subtype.ext h))
        change c k * (c j * ((fun m => hH.eigenvectorBasis (e k).val m) ⬝ᵥ
          (fun m => hH.eigenvectorBasis (e j).val m))) = 0
        rw [dotProduct_eigvec_ne hH hne]; ring
      · intro h; exact absurd (Finset.mem_univ j) h
    have hLx : L *ᵥ x = ∑ j : Fin S.card, (c j * μ (e j).val) • ev (e j).val := by
      change L *ᵥ (∑ j : Fin S.card, c j • ev (e j).val) = _
      rw [Matrix.mulVec_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mulVec_smul, heig_mul (e j).val, smul_smul]
    have hdot_xLx : x ⬝ᵥ (L *ᵥ x) = ∑ j : Fin S.card, c j ^ 2 * μ (e j).val := by
      rw [hLx]
      change (∑ j : Fin S.card, c j • ev (e j).val) ⬝ᵥ
          (∑ k : Fin S.card, (c k * μ (e k).val) • ev (e k).val) = _
      simp_rw [dotProduct_sum, sum_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single j]
      · rw [dotProduct_eigvec_self hH (e j).val]; ring
      · intro k _ hkj
        have hne : (e k).val ≠ (e j).val := fun h => hkj (e.injective (Subtype.ext h))
        change c k * (c j * μ (e j).val * ((fun m => hH.eigenvectorBasis (e k).val m) ⬝ᵥ
          (fun m => hH.eigenvectorBasis (e j).val m))) = 0
        rw [dotProduct_eigvec_ne hH hne]; ring
      · intro h; exact absurd (Finset.mem_univ j) h
    have hex_nz : ∃ j0 : Fin S.card, c j0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hcne (funext hall)
    obtain ⟨j0, hj0⟩ := hex_nz
    have hstrict : ∑ j : Fin S.card, c j ^ 2 * μ (e j).val <
        ∑ j : Fin S.card, c j ^ 2 * dbar := by
      apply Finset.sum_lt_sum
      · intro j _
        have hlt : μ (e j).val < dbar := (Finset.mem_filter.mp (e j).2).2
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (sq_nonneg _)
      · refine ⟨j0, Finset.mem_univ j0, ?_⟩
        have hlt : μ (e j0).val < dbar := (Finset.mem_filter.mp (e j0).2).2
        exact mul_lt_mul_of_pos_left hlt (sq_pos_of_ne_zero hj0)
    rw [hdot_xx, hdot_xLx] at hq_ge
    have hswap : dbar * ∑ j : Fin S.card, c j ^ 2 = ∑ j : Fin S.card, c j ^ 2 * dbar := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    linarith
  have hsum_strict : ∑ i ∈ S, (dbar - μ i) < (r : ℝ) * dbar := by
    by_cases h0 : ∃ i0 ∈ S, μ i0 = 0
    · obtain ⟨i0, hi0S, hi0z⟩ := h0
      have hsub : ∑ i ∈ S.erase i0, (dbar - μ i) ≤ ((S.erase i0).card : ℝ) * dbar := by
        calc ∑ i ∈ S.erase i0, (dbar - μ i)
            ≤ ∑ _i ∈ S.erase i0, dbar :=
              Finset.sum_le_sum fun i _ => sub_le_self _ (hμ_nn i)
          _ = ((S.erase i0).card : ℝ) * dbar := by simp [nsmul_eq_mul]
      have hcard_er : ((S.erase i0).card : ℝ) ≤ (r : ℝ) - 1 := by
        have := Finset.card_erase_of_mem hi0S
        have h1 : (S.erase i0).card + 1 ≤ r := by omega
        have h1R : ((S.erase i0).card : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
        linarith
      -- Wait: if r = 1, S = {i0}, LE = 2*dbar = 2*r*dbar!
      -- So for strict inequality we need 2 <= r (and there is a nonzero elem if S.card >= 2)!
      have hsum_eq : ∑ i ∈ S, (dbar - μ i) = dbar + ∑ i ∈ S.erase i0, (dbar - μ i) := by
        rw [← Finset.add_sum_erase S _ hi0S, hi0z, sub_zero]
      by_cases hempty : (S.erase i0).Nonempty
      · obtain ⟨i1, hi1⟩ := hempty
        have hne : i1 ≠ i0 := (Finset.mem_erase.mp hi1).1
        have hpos1 : 0 < μ i1 := lt_of_le_of_ne (hμ_nn i1)
          (fun hz => hne (hzero_unique i1 i0 hz.symm hi0z))
        have hlt1 : ∑ i ∈ S.erase i0, (dbar - μ i) < ((S.erase i0).card : ℝ) * dbar := by
          calc ∑ i ∈ S.erase i0, (dbar - μ i)
              < ∑ _i ∈ S.erase i0, dbar := by
                apply Finset.sum_lt_sum
                · intro i _; exact sub_le_self _ (hμ_nn i)
                · exact ⟨i1, hi1, by linarith⟩
            _ = ((S.erase i0).card : ℝ) * dbar := by simp [nsmul_eq_mul]
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty, add_zero] at hsum_eq
        have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        rw [hsum_eq]; nlinarith
    · push Not at h0
      have hle : ∑ i ∈ S, (dbar - μ i) ≤ (S.card : ℝ) * dbar := by
        calc ∑ i ∈ S, (dbar - μ i)
            ≤ ∑ _i ∈ S, dbar := Finset.sum_le_sum fun i _ => sub_le_self _ (hμ_nn i)
          _ = (S.card : ℝ) * dbar := by simp [nsmul_eq_mul]
      by_cases hSne : S.Nonempty
      · obtain ⟨i0, hi0⟩ := hSne
        have hpos0 : 0 < μ i0 := lt_of_le_of_ne (hμ_nn i0) (Ne.symm (h0 i0 hi0))
        have hlt : ∑ i ∈ S, (dbar - μ i) < (S.card : ℝ) * dbar := by
          calc ∑ i ∈ S, (dbar - μ i)
              < ∑ _i ∈ S, dbar := by
                apply Finset.sum_lt_sum
                · intro i _; exact sub_le_self _ (hμ_nn i)
                · exact ⟨i0, hi0, by linarith⟩
            _ = (S.card : ℝ) * dbar := by simp [nsmul_eq_mul]
        have hSR : (S.card : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hS_card
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        rw [hSne, Finset.sum_empty]
        positivity
  linarith

end SpectralCodimR

section UnboundedFamily

private lemma ub_div_lt {k B : ℕ} (hB : 0 < B) (u : Fin (k * B)) : u.val / B < k :=
  (Nat.div_lt_iff_lt_mul hB).mpr u.isLt

private lemma ub_mul_add_lt {k B j c : ℕ} (hj : j < k) (hc : c < B) : j * B + c < k * B :=
  calc j * B + c < j * B + B := by omega
    _ = (j + 1) * B := by ring
    _ ≤ k * B := Nat.mul_le_mul_right B hj

private lemma ub_mul_add_div {B j c : ℕ} (hB : 0 < B) (hc : c < B) : (j * B + c) / B = j := by
  rw [mul_comm j B, Nat.mul_add_div hB, Nat.div_eq_of_lt hc]; omega

private lemma ub_mul_add_mod {B j c : ℕ} (hc : c < B) : (j * B + c) % B = c := by
  rw [mul_comm j B, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- Missing `P_3` relation inside block `R_j` (local offsets `x, y ∈ [a, B)`). -/
def isMissingP3Local (t x y : ℕ) : Prop :=
  let a := 3 * t - 3
  a ≤ x ∧ a ≤ y ∧ (x - a) / 3 = (y - a) / 3 ∧
    ((x - a) + 1 = y - a ∨ (y - a) + 1 = x - a)

instance dec_isMissingP3Local (t x y : ℕ) : Decidable (isMissingP3Local t x y) :=
  inferInstanceAs (Decidable (3 * t - 3 ≤ x ∧ 3 * t - 3 ≤ y ∧
    (x - (3 * t - 3)) / 3 = (y - (3 * t - 3)) / 3 ∧
    ((x - (3 * t - 3)) + 1 = y - (3 * t - 3) ∨
     (y - (3 * t - 3)) + 1 = x - (3 * t - 3))))

/-- Adjacency relation for the star-bridged multi-block graph `H_{k, t}`
    on `Fin (k * (6 * t - 3))`. -/
def ubAdj (k t : ℕ) (u v : Fin (k * (6 * t - 3))) : Prop :=
  let B := 6 * t - 3
  let a := 3 * t - 3
  let bu := u.val / B
  let bv := v.val / B
  let lu := u.val % B
  let lv := v.val % B
  u.val ≠ v.val ∧
    ((bu = bv ∧
        ((lu < a ∧ lv < a) ∨
         (a ≤ lu ∧ a ≤ lv ∧ ¬isMissingP3Local t lu lv) ∨
         (lu = 0 ∧ lv = a) ∨ (lu = a ∧ lv = 0))) ∨
     (u.val = 0 ∧ lv = 0 ∧ 0 < bv) ∨
     (v.val = 0 ∧ lu = 0 ∧ 0 < bu))

instance dec_ubAdj (k t : ℕ) (u v : Fin (k * (6 * t - 3))) : Decidable (ubAdj k t u v) :=
  inferInstanceAs (Decidable (u.val ≠ v.val ∧
    ((u.val / (6 * t - 3) = v.val / (6 * t - 3) ∧
        ((u.val % (6 * t - 3) < 3 * t - 3 ∧ v.val % (6 * t - 3) < 3 * t - 3) ∨
         (3 * t - 3 ≤ u.val % (6 * t - 3) ∧ 3 * t - 3 ≤ v.val % (6 * t - 3) ∧
          ¬isMissingP3Local t (u.val % (6 * t - 3)) (v.val % (6 * t - 3))) ∨
         (u.val % (6 * t - 3) = 0 ∧ v.val % (6 * t - 3) = 3 * t - 3) ∨
         (u.val % (6 * t - 3) = 3 * t - 3 ∧ v.val % (6 * t - 3) = 0))) ∨
     (u.val = 0 ∧ v.val % (6 * t - 3) = 0 ∧ 0 < v.val / (6 * t - 3)) ∨
     (v.val = 0 ∧ u.val % (6 * t - 3) = 0 ∧ 0 < u.val / (6 * t - 3)))))

/-- The unbounded violation family `H_{k, t}` (`k ≥ 1`, `t ≥ 7`). -/
def unboundedGraph (k t : ℕ) (_hk : 1 ≤ k) (_ht : 7 ≤ t) :
    SimpleGraph (Fin (k * (6 * t - 3))) where
  Adj := ubAdj k t
  symm := ⟨fun u v h => by
    unfold ubAdj isMissingP3Local at h ⊢
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hb, hloc⟩ | hs1 | hs2
    · left; refine ⟨hb.symm, ?_⟩
      rcases hloc with hL | ⟨h1, h2, hnm⟩ | hb1 | hb2
      · exact Or.inl hL.symm
      · exact Or.inr (Or.inl ⟨h2, h1, fun hm =>
          hnm ⟨h1, h2, hm.2.2.1.symm, hm.2.2.2.symm⟩⟩)
      · exact Or.inr (Or.inr (Or.inr hb1.symm))
      · exact Or.inr (Or.inr (Or.inl hb2.symm))
    · exact Or.inr (Or.inr hs1)
    · exact Or.inr (Or.inl hs2)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance decRel_unboundedGraph (k t : ℕ) (hk : 1 ≤ k) (ht : 7 ≤ t) :
    DecidableRel (unboundedGraph k t hk ht).Adj :=
  fun u v => inferInstanceAs (Decidable (ubAdj k t u v))

/-- `unboundedGraph k t hk ht` is connected for all `k ≥ 1`, `t ≥ 7`. -/
theorem unboundedGraph_connected (k t : ℕ) (hk : 1 ≤ k) (ht : 7 ≤ t) :
    (unboundedGraph k t hk ht).Connected := by
  let G := unboundedGraph k t hk ht
  let B := 6 * t - 3
  let a := 3 * t - 3
  have hB_pos : 0 < B := by omega
  have hN_pos : 0 < k * B := Nat.mul_pos (by omega) hB_pos
  let v0 : Fin (k * B) := ⟨0, hN_pos⟩
  have hjB_lt : ∀ j c, j < k → c < B → j * B + c < k * B := fun j c hj hc => by
    calc j * B + c < j * B + B := by omega
      _ = (j + 1) * B := by ring
      _ ≤ k * B := Nat.mul_le_mul_right B hj
  have hhead_reach : ∀ j : ℕ, (hj : j < k) → G.Reachable v0 ⟨j * B, by
      simpa using hjB_lt j 0 hj hB_pos⟩ := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; simp [v0]
    · have hadj : G.Adj v0 ⟨j * B, by simpa using hjB_lt j 0 hj hB_pos⟩ := by
        refine ⟨by dsimp [v0]; have := Nat.mul_pos (Nat.pos_of_ne_zero h0) hB_pos; omega,
          Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩
        · exact Nat.mul_mod_left j B
        · change 0 < (j * B) / B; rw [Nat.mul_div_cancel j hB_pos]; omega
      exact hadj.reachable
  have hto_head : ∀ u : Fin (k * B),
      G.Reachable ⟨(u.val / B) * B,
        lt_of_le_of_lt (Nat.div_mul_le_self u.val B) u.isLt⟩ u := by
    intro u
    let j := u.val / B
    let lu := u.val % B
    have hdiv_lt : j < k := by
      have : j * B ≤ u.val := Nat.div_mul_le_self u.val B
      nlinarith [u.isLt]
    have hlu_lt : lu < B := Nat.mod_lt u.val hB_pos
    have hu_eq : u.val = j * B + lu := by
      have := Nat.div_add_mod u.val B; dsimp [j, lu]; linarith
    let hj : Fin (k * B) := ⟨j * B, by simpa using hjB_lt j 0 hdiv_lt hB_pos⟩
    let ha : Fin (k * B) := ⟨j * B + a, hjB_lt j a hdiv_lt (by omega)⟩
    let hb : Fin (k * B) := ⟨j * B + a + 3, by
      rw [show j * B + a + 3 = j * B + (a + 3) by omega]
      exact hjB_lt j (a + 3) hdiv_lt (by omega)⟩
    have hhj_d : hj.val / B = j := by dsimp [hj]; exact Nat.mul_div_cancel j hB_pos
    have hhj_m : hj.val % B = 0 := by dsimp [hj]; exact Nat.mul_mod_left j B
    have hha_d : ha.val / B = j := by
      dsimp [ha]; rw [mul_comm j B, Nat.mul_add_div hB_pos,
        Nat.div_eq_of_lt (by omega : a < B)]; omega
    have hha_m : ha.val % B = a := by
      dsimp [ha]; rw [mul_comm j B, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : a < B)]
    have hhb_d : hb.val / B = j := by
      dsimp [hb]
      rw [show j * B + a + 3 = B * j + (a + 3) by ring,
        Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (by omega : a + 3 < B)]; omega
    have hhb_m : hb.val % B = a + 3 := by
      dsimp [hb]
      rw [show j * B + a + 3 = B * j + (a + 3) by ring,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : a + 3 < B)]
    by_cases hL : lu < a
    · by_cases hlu0 : lu = 0
      · have : hj = u := Fin.ext (by dsimp [hj]; omega)
        change G.Reachable hj u; rw [this]
      · have hadj : G.Adj hj u :=
          ⟨by dsimp [hj]; omega,
            Or.inl ⟨by rw [hhj_d], Or.inl ⟨by rw [hhj_m]; omega, hL⟩⟩⟩
        exact hadj.reachable
    · have hbridge : G.Adj hj ha :=
        ⟨by dsimp [hj, ha]; omega,
          Or.inl ⟨by rw [hhj_d, hha_d], Or.inr (Or.inr (Or.inl ⟨hhj_m, hha_m⟩))⟩⟩
      have hha_to_u : G.Reachable ha u := by
        by_cases hq : (lu - a) / 3 = 0
        · by_cases hua : lu = a
          · have : ha = u := Fin.ext (by dsimp [ha]; omega); rw [this]
          · have h1 : G.Adj ha hb := by
              refine ⟨by dsimp [ha, hb]; omega, Or.inl ⟨by rw [hha_d, hhb_d],
                Or.inr (Or.inl ⟨by rw [hha_m], by rw [hhb_m]; omega, ?_⟩)⟩⟩
              rw [hha_m, hhb_m]; intro hm; unfold isMissingP3Local at hm; dsimp [a] at hm; omega
            have h2 : G.Adj hb u := by
              refine ⟨by dsimp [hb]; omega, Or.inl ⟨by rw [hhb_d],
                Or.inr (Or.inl ⟨by rw [hhb_m]; omega, by change a ≤ lu; omega, ?_⟩)⟩⟩
              rw [hhb_m]; intro hm; unfold isMissingP3Local at hm
              have hsub3 : a + 3 - (3 * t - 3) = 3 := by dsimp [a]; omega
              have hsub_u : u.val % B - (3 * t - 3) = lu - a := by dsimp [lu, a]
              dsimp only [B, a] at hm hL hq hua hsub3 hsub_u
              rw [hsub3] at hm; omega
            exact h1.reachable.trans h2.reachable
        · have h1 : G.Adj ha u := by
            refine ⟨by dsimp [ha]; omega, Or.inl ⟨by rw [hha_d],
              Or.inr (Or.inl ⟨by rw [hha_m], by change a ≤ lu; omega, ?_⟩)⟩⟩
            rw [hha_m]; intro hm; unfold isMissingP3Local at hm
            have hsub0 : a - (3 * t - 3) = 0 := by dsimp [a]; omega
            dsimp only [B, a, lu] at hm hL hq hsub0
            rw [hsub0] at hm; omega
          exact h1.reachable
      exact hbridge.reachable.trans hha_to_u
  have hto_v0 : ∀ u : Fin (k * B), G.Reachable v0 u := fun u => by
    have hdiv_lt : u.val / B < k := by
      have := Nat.div_mul_le_self u.val B; nlinarith [u.isLt]
    exact (hhead_reach (u.val / B) hdiv_lt).trans (hto_head u)
  exact {
    preconnected := fun u v => (hto_v0 u).symm.trans (hto_v0 v)
    nonempty := ⟨v0⟩
  }

/-- `indepNumber (unboundedGraph k t hk ht) = 3 * k` for all `k ≥ 1`, `t ≥ 7`. -/
theorem unboundedGraph_indepNumber (k t : ℕ) (hk : 1 ≤ k) (ht : 7 ≤ t) :
    indepNumber (unboundedGraph k t hk ht) = 3 * k := by
  classical
  let G := unboundedGraph k t hk ht
  let B := 6 * t - 3
  let a := 3 * t - 3
  have hB_pos : 0 < B := by omega
  apply le_antisymm
  · unfold indepNumber
    apply Finset.sup_le
    intro S hS
    have hind : IsIndepSet G S := (Finset.mem_filter.mp hS).2
    let blk : ℕ → Finset (Fin (k * B)) := fun j => S.filter fun u => u.val / B = j
    have hS_part : S = (Finset.range k).biUnion blk := by
      ext u; simp only [blk, mem_biUnion, mem_range, mem_filter]
      constructor
      · intro hu
        have : u.val / B < k := by have := Nat.div_mul_le_self u.val B; nlinarith [u.isLt]
        exact ⟨u.val / B, this, hu, rfl⟩
      · intro ⟨_, _, hu, _⟩; exact hu
    have hblk_le : ∀ j ∈ Finset.range k, (blk j).card ≤ 3 := by
      intro j _
      let C1 := (blk j).filter fun u => u.val % B < a
      let C2 := (blk j).filter fun u => a ≤ u.val % B ∧ (u.val % B - a) % 3 = 1
      let C3 := (blk j).filter fun u => a ≤ u.val % B ∧ (u.val % B - a) % 3 ≠ 1
      have hsub : blk j ⊆ C1 ∪ (C2 ∪ C3) := by
        intro u hu
        simp only [C1, C2, C3, mem_union, mem_filter]
        by_cases hL : u.val % B < a
        · exact Or.inl ⟨hu, hL⟩
        · by_cases hr : (u.val % B - a) % 3 = 1
          · exact Or.inr (Or.inl ⟨hu, by omega, hr⟩)
          · exact Or.inr (Or.inr ⟨hu, by omega, hr⟩)
      have hc1 : C1.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
        by_contra hne
        have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
        have hbu := (mem_filter.mp hu'.1).2; have hbv := (mem_filter.mp hv'.1).2
        exact hind u (mem_filter.mp hu'.1).1 v (mem_filter.mp hv'.1).1
          ⟨Fin.val_ne_of_ne hne, Or.inl ⟨hbu.trans hbv.symm, Or.inl ⟨hu'.2, hv'.2⟩⟩⟩
      have hc2 : C2.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
        by_contra hne
        have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
        have hbu := (mem_filter.mp hu'.1).2; have hbv := (mem_filter.mp hv'.1).2
        refine hind u (mem_filter.mp hu'.1).1 v (mem_filter.mp hv'.1).1
          ⟨Fin.val_ne_of_ne hne, Or.inl ⟨hbu.trans hbv.symm,
            Or.inr (Or.inl ⟨hu'.2.1, hv'.2.1, ?_⟩)⟩⟩
        intro hm; unfold isMissingP3Local at hm
        dsimp only [B, a] at hu' hv' hm; omega
      have hc3 : C3.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
        by_contra hne
        have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
        have hbu := (mem_filter.mp hu'.1).2; have hbv := (mem_filter.mp hv'.1).2
        refine hind u (mem_filter.mp hu'.1).1 v (mem_filter.mp hv'.1).1
          ⟨Fin.val_ne_of_ne hne, Or.inl ⟨hbu.trans hbv.symm,
            Or.inr (Or.inl ⟨hu'.2.1, hv'.2.1, ?_⟩)⟩⟩
        intro hm; unfold isMissingP3Local at hm
        dsimp only [B, a] at hu' hv' hm; omega
      calc (blk j).card ≤ (C1 ∪ (C2 ∪ C3)).card := card_le_card hsub
        _ ≤ C1.card + (C2.card + C3.card) := by grw [card_union_le, card_union_le]
        _ ≤ 3 := by omega
    calc S.card = ((Finset.range k).biUnion blk).card := by rw [hS_part]
      _ ≤ ∑ j ∈ Finset.range k, (blk j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range k, 3 := sum_le_sum hblk_le
      _ = 3 * k := by simp [mul_comm]
  · have hjB_lt : ∀ j c, j < k → c < B → j * B + c < k * B := fun j c hj hc => by
      calc j * B + c < j * B + B := by omega
        _ = (j + 1) * B := by ring
        _ ≤ k * B := Nat.mul_le_mul_right B hj
    let trip : ℕ → Finset (Fin (k * B)) := fun j =>
      if hj : j < k then
        {⟨j * B + 1, hjB_lt j 1 hj (by omega)⟩,
         ⟨j * B + a + 3, by rw [show j * B + a + 3 = j * B + (a + 3) by omega]
                            exact hjB_lt j (a + 3) hj (by omega)⟩,
         ⟨j * B + a + 4, by rw [show j * B + a + 4 = j * B + (a + 4) by omega]
                            exact hjB_lt j (a + 4) hj (by omega)⟩}
      else ∅
    let I : Finset (Fin (k * B)) := (Finset.range k).biUnion trip
    have ht_eq : ∀ j (hj : j < k), trip j =
        {⟨j * B + 1, hjB_lt j 1 hj (by omega)⟩,
         ⟨j * B + a + 3, by rw [show j * B + a + 3 = j * B + (a + 3) by omega]
                            exact hjB_lt j (a + 3) hj (by omega)⟩,
         ⟨j * B + a + 4, by rw [show j * B + a + 4 = j * B + (a + 4) by omega]
                            exact hjB_lt j (a + 4) hj (by omega)⟩} := fun j hj => by
      change (if h : j < k then _ else ∅) = _; simp [hj]
    have hmod_add : ∀ j c, c < B → (j * B + c) % B = c := fun j c hc => by
      rw [mul_comm j B, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have hdiv_add : ∀ j c, c < B → (j * B + c) / B = j := fun j c hc => by
      rw [mul_comm j B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hc]; omega
    have hcard_I : I.card = 3 * k := by
      have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) trip := by
        intro j1 h1 j2 h2 hne
        have hj1 := mem_range.mp h1; have hj2 := mem_range.mp h2
        change Disjoint (trip j1) (trip j2)
        rw [ht_eq j1 hj1, ht_eq j2 hj2, Finset.disjoint_left]
        intro u hu1 hu2
        simp only [mem_insert, mem_singleton, Fin.ext_iff] at hu1 hu2
        have d1 : u.val / B = j1 := by
          rcases hu1 with h | h | h <;> rw [h]
          · exact hdiv_add j1 1 (by omega)
          · rw [show j1 * B + a + 3 = j1 * B + (a + 3) by omega]
            exact hdiv_add j1 (a + 3) (by omega)
          · rw [show j1 * B + a + 4 = j1 * B + (a + 4) by omega]
            exact hdiv_add j1 (a + 4) (by omega)
        have d2 : u.val / B = j2 := by
          rcases hu2 with h | h | h <;> rw [h]
          · exact hdiv_add j2 1 (by omega)
          · rw [show j2 * B + a + 3 = j2 * B + (a + 3) by omega]
            exact hdiv_add j2 (a + 3) (by omega)
          · rw [show j2 * B + a + 4 = j2 * B + (a + 4) by omega]
            exact hdiv_add j2 (a + 4) (by omega)
        omega
      rw [show I = (Finset.range k).biUnion trip from rfl, card_biUnion hdisj]
      have hc : ∀ j ∈ Finset.range k, (trip j).card = 3 := fun j hj => by
        have hjlt := mem_range.mp hj
        rw [ht_eq j hjlt]
        have h12 : (⟨j * B + 1, hjB_lt j 1 hjlt (by omega)⟩ : Fin (k * B)) ≠
            ⟨j * B + a + 3, by rw [show j * B + a + 3 = j * B + (a + 3) by omega]
                               exact hjB_lt j (a + 3) hjlt (by omega)⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        have h13 : (⟨j * B + 1, hjB_lt j 1 hjlt (by omega)⟩ : Fin (k * B)) ≠
            ⟨j * B + a + 4, by rw [show j * B + a + 4 = j * B + (a + 4) by omega]
                               exact hjB_lt j (a + 4) hjlt (by omega)⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        have h23 : (⟨j * B + a + 3, by rw [show j * B + a + 3 = j * B + (a + 3) by omega]
                                       exact hjB_lt j (a + 3) hjlt (by omega)⟩ : Fin (k * B)) ≠
            ⟨j * B + a + 4, by rw [show j * B + a + 4 = j * B + (a + 4) by omega]
                               exact hjB_lt j (a + 4) hjlt (by omega)⟩ :=
          fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
      rw [sum_congr rfl hc]; simp [mul_comm]
    have hind_I : IsIndepSet G I := by
      intro u hu v hv hadj
      simp only [I, mem_biUnion, mem_range] at hu hv
      obtain ⟨ju, hju, huT⟩ := hu; obtain ⟨jv, hjv, hvT⟩ := hv
      rw [ht_eq ju hju] at huT; rw [ht_eq jv hjv] at hvT
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at huT hvT
      have hmu : u.val % B = 1 ∨ u.val % B = a + 3 ∨ u.val % B = a + 4 := by
        rcases huT with h | h | h <;> rw [h]
        · exact Or.inl (hmod_add ju 1 (by omega))
        · right; left; rw [show ju * B + a + 3 = ju * B + (a + 3) by omega]
          exact hmod_add ju (a + 3) (by omega)
        · right; right; rw [show ju * B + a + 4 = ju * B + (a + 4) by omega]
          exact hmod_add ju (a + 4) (by omega)
      have hmv : v.val % B = 1 ∨ v.val % B = a + 3 ∨ v.val % B = a + 4 := by
        rcases hvT with h | h | h <;> rw [h]
        · exact Or.inl (hmod_add jv 1 (by omega))
        · right; left; rw [show jv * B + a + 3 = jv * B + (a + 3) by omega]
          exact hmod_add jv (a + 3) (by omega)
        · right; right; rw [show jv * B + a + 4 = jv * B + (a + 4) by omega]
          exact hmod_add jv (a + 4) (by omega)
      change ubAdj k t u v at hadj
      unfold ubAdj isMissingP3Local at hadj
      have hdu : u.val / B = ju := by
        rcases huT with h | h | h <;> rw [h]
        · exact hdiv_add ju 1 (by omega)
        · rw [show ju * B + a + 3 = ju * B + (a + 3) by omega]
          exact hdiv_add ju (a + 3) (by omega)
        · rw [show ju * B + a + 4 = ju * B + (a + 4) by omega]
          exact hdiv_add ju (a + 4) (by omega)
      have hdv : v.val / B = jv := by
        rcases hvT with h | h | h <;> rw [h]
        · exact hdiv_add jv 1 (by omega)
        · rw [show jv * B + a + 3 = jv * B + (a + 3) by omega]
          exact hdiv_add jv (a + 3) (by omega)
        · rw [show jv * B + a + 4 = jv * B + (a + 4) by omega]
          exact hdiv_add jv (a + 4) (by omega)
      have hne_uv : u.val ≠ v.val := hadj.1
      rcases hadj.2 with ⟨hblk, hloc⟩ | ⟨h0, hlv0, _⟩ | ⟨h0, hlu0, _⟩
      · have hjeq : ju = jv := hdu.symm.trans (hblk.trans hdv)
        have hmu' : u.val % B = 1 ∨ u.val % B = a + 3 ∨ u.val % B = a + 4 := hmu
        have hmv' : v.val % B = 1 ∨ v.val % B = a + 3 ∨ v.val % B = a + 4 := hmv
        have hd_u : u.val = ju * B + u.val % B := by
          have := Nat.div_add_mod u.val B; rw [hdu] at this; linarith
        have hd_v : v.val = jv * B + v.val % B := by
          have := Nat.div_add_mod v.val B; rw [hdv] at this; linarith
        dsimp only [B, a] at hmu' hmv' hblk hloc hdu hdv hd_u hd_v
        rcases hloc with ⟨h1, h2⟩ | ⟨h1, h2, hnm⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hmu' with m1 | m1 | m1 <;> rcases hmv' with m2 | m2 | m2
          · exact hne_uv (by rw [hd_u, hd_v, hjeq, m1, m2])
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        · rcases hmu' with m1 | m1 | m1 <;> rcases hmv' with m2 | m2 | m2
          · omega
          · omega
          · omega
          · omega
          · exact hne_uv (by rw [hd_u, hd_v, hjeq, m1, m2])
          · exact hnm ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
          · omega
          · exact hnm ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
          · exact hne_uv (by rw [hd_u, hd_v, hjeq, m1, m2])
        · rcases hmu' with m1 | m1 | m1 <;> omega
        · rcases hmv' with m2 | m2 | m2 <;> omega
      · dsimp only [B, a] at hmv hlv0; rcases hmv with m2 | m2 | m2 <;> omega
      · dsimp only [B, a] at hmu hlu0; rcases hmu with m1 | m1 | m1 <;> omega
    have hmem : I ∈ Finset.univ.powerset.filter (IsIndepSet G) :=
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ I), hind_I⟩
    calc 3 * k = I.card := hcard_I.symm
      _ ≤ indepNumber G := Finset.le_sup (f := Finset.card) hmem

/-- Exact average degree formula for `unboundedGraph`:
    `avgDegree H_{k, t} = (3 * t - 3) - (k * (t - 7) + 2) / (k * (6 * t - 3))`. -/
theorem unboundedGraph_avgDegree_le (k t : ℕ) (hk : 1 ≤ k) (ht : 7 ≤ t) :
    avgDegree (unboundedGraph k t hk ht) =
      ((3 * t - 3 : ℕ) : ℝ) -
        ((k * (t - 7) + 2 : ℕ) : ℝ) / ((k * (6 * t - 3) : ℕ) : ℝ) := by
  classical
  let G := unboundedGraph k t hk ht
  let B := 6 * t - 3
  let a := 3 * t - 3
  have hB_pos : 0 < B := by omega
  have hN_pos : 0 < k * B := Nat.mul_pos (by omega) hB_pos
  have hmod_add : ∀ j c, c < B → (j * B + c) % B = c := fun j c hc => by
    rw [mul_comm j B, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have hdiv_add : ∀ j c, c < B → (j * B + c) / B = j := fun j c hc => by
    rw [mul_comm j B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hc]; omega
  -- Total degree of each vertex u
  have hdeg_eq : ∀ u : Fin (k * B),
      G.degree u =
        (if u.val % B < a then (a - 1) + (if u.val % B = 0 then 1 else 0)
         else (3 * t - 1) - (if (u.val % B - a) % 3 = 1 then 2 else 1) +
           (if u.val % B = a then 1 else 0)) +
        (if u.val = 0 then k - 1 else if u.val % B = 0 then 1 else 0) := by
    intro u
    let j := u.val / B
    let lu := u.val % B
    have hj_lt : j < k := ub_div_lt hB_pos u
    have hlu_lt : lu < B := Nat.mod_lt u.val hB_pos
    have hu_eq : u.val = j * B + lu := by
      have d := Nat.div_add_mod u.val B; dsimp only [j, lu]
      rw [mul_comm B] at d; exact d.symm
    let inBlk := Finset.univ.filter fun v : Fin (k * B) => v.val / B = j ∧ G.Adj u v
    let outBlk := Finset.univ.filter fun v : Fin (k * B) => v.val / B ≠ j ∧ G.Adj u v
    have hnf : G.neighborFinset u = inBlk ∪ outBlk := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, inBlk, outBlk, mem_union, mem_filter,
        mem_univ, true_and]; tauto
    have hdisj : Disjoint inBlk outBlk := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; contradiction
    -- Star bridge edges (cross-block)
    have hstar : outBlk.card =
        if u.val = 0 then k - 1 else if u.val % B = 0 then 1 else 0 := by
      by_cases hu0 : u.val = 0
      · have hj0 : j = 0 := by dsimp [j]; rw [hu0]; simp
        let f : ℕ → Fin (k * B) := fun j' => ⟨(j' * B) % (k * B), Nat.mod_lt _ hN_pos⟩
        have heq : outBlk = (Finset.Ico 1 k).image f := by
          ext v
          simp only [outBlk, mem_filter, mem_univ, true_and, mem_image, mem_Ico]
          change (v.val / B ≠ j ∧ ubAdj k t u v) ↔ ∃ j', (1 ≤ j' ∧ j' < k) ∧ f j' = v
          constructor
          · intro ⟨hne, _, h⟩
            rcases h with ⟨hb, _⟩ | ⟨_, hlv0, hbv⟩ | ⟨hv0, _, _⟩
            · exact absurd hb.symm hne
            · have hbv_lt : v.val / B < k := ub_div_lt hB_pos v
              have hv_mul : (v.val / B) * B = v.val := by
                have := Nat.div_add_mod v.val B
                dsimp only [B] at hlv0 this ⊢; rw [mul_comm]; omega
              refine ⟨v.val / B, ⟨hbv, hbv_lt⟩, Fin.ext ?_⟩
              dsimp [f]; rw [hv_mul, Nat.mod_eq_of_lt v.isLt]
            · omega
          · rintro ⟨j', ⟨hj1, hjk⟩, hfv⟩
            have hlt : j' * B < k * B := by simpa using ub_mul_add_lt hjk hB_pos
            have hveq : v.val = j' * B := by
              have := congr_arg Fin.val hfv; dsimp [f] at this
              rw [Nat.mod_eq_of_lt hlt] at this; exact this.symm
            refine ⟨by rw [hveq, Nat.mul_div_cancel j' hB_pos, hj0]; omega,
              by have := Nat.mul_pos (show 0 < j' by omega) hB_pos; omega,
              Or.inr (Or.inl ⟨hu0, ?_, ?_⟩)⟩
            · rw [hveq]; exact Nat.mul_mod_left j' B
            · rw [hveq, Nat.mul_div_cancel j' hB_pos]; omega
        have hinj : Set.InjOn f (Finset.Ico 1 k : Set ℕ) := by
          intro j1 h1 j2 h2 hf
          simp only [mem_coe, mem_Ico] at h1 h2
          have hlt1 : j1 * B < k * B := by simpa using ub_mul_add_lt h1.2 hB_pos
          have hlt2 : j2 * B < k * B := by simpa using ub_mul_add_lt h2.2 hB_pos
          have := congr_arg Fin.val hf; dsimp [f] at this
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
          exact Nat.eq_of_mul_eq_mul_right hB_pos this
        rw [heq, Finset.card_image_of_injOn hinj, Nat.card_Ico]; simp [hu0]
      · by_cases hlu0 : u.val % B = 0
        · have hjpos : 0 < j := by
            by_contra h
            have hjz : u.val / B = 0 := Nat.eq_zero_of_not_pos h
            have d := Nat.div_add_mod u.val B
            rw [hjz, hlu0] at d; simp at d; exact hu0 d.symm
          have heq : outBlk = {⟨0, hN_pos⟩} := by
            ext v
            simp only [outBlk, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
            change (v.val / B ≠ j ∧ ubAdj k t u v) ↔ v.val = 0
            constructor
            · intro ⟨hne, _, h⟩
              rcases h with ⟨hb, _⟩ | ⟨h0, _, _⟩ | ⟨hv0, _, _⟩
              · exact absurd hb.symm hne
              · exact absurd h0 hu0
              · exact hv0
            · intro hv0
              refine ⟨by rw [hv0]; simp; omega, by omega,
                Or.inr (Or.inr ⟨hv0, hlu0, hjpos⟩)⟩
          rw [heq, card_singleton]; simp [hu0, hlu0]
        · have heq : outBlk = ∅ := by
            ext v; simp only [outBlk, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            intro ⟨hne, _, h⟩
            rcases h with ⟨hb, _⟩ | ⟨h0, _, _⟩ | ⟨_, hl0, _⟩
            · exact hne hb.symm
            · exact hu0 h0
            · exact hlu0 hl0
          rw [heq, card_empty]; simp [hu0, hlu0]
    -- In-block degree count via offset bijection onto Fin B
    have hin : inBlk.card =
        if lu < a then (a - 1) + (if lu = 0 then 1 else 0)
        else (3 * t - 1) - (if (lu - a) % 3 = 1 then 2 else 1) +
          (if lu = a then 1 else 0) := by
      let Loff : Finset (Fin B) := Finset.univ.filter fun r => r.val < a
      let Roff : Finset (Fin B) := Finset.univ.filter fun r => a ≤ r.val
      have hLcard : Loff.card = a := by
        have : Loff = (Finset.range a).attach.image fun x =>
            (⟨x.1, by have := mem_range.mp x.2; omega⟩ : Fin B) := by
          ext r; simp [Loff, Fin.ext_iff]
        rw [this, card_image_of_injective _ (fun x y h =>
          Subtype.ext (congr_arg Fin.val h)), card_attach, card_range]
      have hRcard : Roff.card = 3 * t := by
        have hReq : Roff = Finset.univ.filter fun r : Fin B => ¬r.val < a := by
          ext r; simp only [Roff, mem_filter, mem_univ, true_and]; omega
        have htot : Loff.card + Roff.card = B := by
          rw [hReq, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
        omega
      let offSet : Finset (Fin B) := inBlk.image fun v => ⟨v.val % B, Nat.mod_lt _ hB_pos⟩
      have hoff_card : inBlk.card = offSet.card := by
        symm; apply Finset.card_image_of_injOn
        intro v1 h1 v2 h2 heq
        have hb1 := (mem_filter.mp h1).2.1; have hb2 := (mem_filter.mp h2).2.1
        have hm := congr_arg Fin.val heq; dsimp at hm
        have d1 := Nat.div_add_mod v1.val B; have d2 := Nat.div_add_mod v2.val B
        rw [hb1] at d1; rw [hb2] at d2
        exact Fin.ext (by omega)
      rw [hoff_card]
      by_cases hluL : lu < a
      · let rlu : Fin B := ⟨lu, hlu_lt⟩
        have hrlu_mem : rlu ∈ Loff := mem_filter.mpr ⟨mem_univ _, hluL⟩
        have heq_off : offSet =
            Loff.erase rlu ∪ (if lu = 0 then {⟨a, by omega⟩} else ∅) := by
          ext r
          simp only [offSet, inBlk, mem_image, mem_filter, mem_univ, true_and,
            mem_union, mem_erase, Loff]
          constructor
          · rintro ⟨v, ⟨hbv, hne, h⟩, hrv⟩
            have hrm : r.val = v.val % B := (congr_arg Fin.val hrv).symm
            dsimp only [j, lu, B, a] at hluL hbv hrm h ⊢
            rcases h with ⟨_, hloc⟩ | ⟨h0, _, hbv_pos⟩ | ⟨hv0, _, hbu_pos⟩
            · rcases hloc with ⟨_, hrL⟩ | ⟨h1, _, _⟩ | ⟨h0, hwa⟩ | ⟨ha, _⟩
              · left; refine ⟨fun he => hne ?_, by omega⟩
                have hr_eq : r.val = u.val % B := congr_arg Fin.val he
                have dv := Nat.div_add_mod v.val B; have du := Nat.div_add_mod u.val B
                dsimp only [B] at dv du hbv hrm hr_eq
                have hjb : v.val / (6 * t - 3) = u.val / (6 * t - 3) := hbv
                rw [hjb] at dv; omega
              · omega
              · right
                have hlu0' : lu = 0 := h0
                rw [ite_eq_left_iff.mpr (fun hn => absurd hlu0' hn), mem_singleton]
                exact Fin.ext (hrm.trans hwa)
              · omega
            · rw [h0, Nat.zero_div] at hbv; omega
            · rw [hv0, Nat.zero_div] at hbv; omega
          · rintro (⟨hne, hrL⟩ | hb)
            · let v : Fin (k * B) := ⟨j * B + r.val, ub_mul_add_lt hj_lt r.isLt⟩
              have hv_d : v.val / B = j := ub_mul_add_div hB_pos r.isLt
              have hv_m : v.val % B = r.val := ub_mul_add_mod r.isLt
              have hv_ne : u.val ≠ v.val := by
                intro heq; apply hne; apply Fin.ext; dsimp [rlu]
                have := congr_arg (· % B) heq; rw [hv_m] at this; exact this.symm
              refine ⟨v, ⟨hv_d, hv_ne,
                Or.inl ⟨hv_d.symm, Or.inl ⟨hluL, ?_⟩⟩⟩, Fin.ext hv_m⟩
              rw [hv_m]; exact hrL
            · split_ifs at hb with h0
              · have hra : r.val = a := congr_arg Fin.val (mem_singleton.mp hb)
                let v : Fin (k * B) := ⟨j * B + a, ub_mul_add_lt hj_lt (by omega)⟩
                have hv_d : v.val / B = j := ub_mul_add_div hB_pos (by omega)
                have hv_m : v.val % B = a := ub_mul_add_mod (by omega)
                refine ⟨v, ⟨hv_d, by dsimp [v]; omega,
                  Or.inl ⟨hv_d.symm, Or.inr (Or.inr (Or.inl ⟨h0, hv_m⟩))⟩⟩,
                  Fin.ext (by dsimp; rw [hv_m, hra])⟩
              · simp at hb
        have hdisj_off : Disjoint (Loff.erase rlu)
            (if lu = 0 then {⟨a, by omega⟩} else ∅) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          split_ifs at h2
          · have hrL := (mem_filter.mp (mem_erase.mp h1).2).2
            have hra := congr_arg Fin.val (mem_singleton.mp h2); dsimp at hra; omega
          · simp at h2
        rw [heq_off, card_union_of_disjoint hdisj_off, card_erase_of_mem hrlu_mem, hLcard]
        simp only [hluL, ite_true]; split_ifs <;> simp
      · have hluR : a ≤ lu := by omega
        let rlu : Fin B := ⟨lu, hlu_lt⟩
        have hrlu_mem : rlu ∈ Roff := mem_filter.mpr ⟨mem_univ _, hluR⟩
        let miss : Finset (Fin B) := Roff.filter fun r => isMissingP3Local t lu r.val
        have heq_off : offSet =
            (Roff.erase rlu \ miss) ∪ (if lu = a then {⟨0, by omega⟩} else ∅) := by
          ext r
          simp only [offSet, inBlk, mem_image, mem_filter, mem_univ, true_and,
            mem_union, mem_sdiff, mem_erase, miss, Roff]
          constructor
          · rintro ⟨v, ⟨hbv, hne, h⟩, hrv⟩
            have hrm : r.val = v.val % B := (congr_arg Fin.val hrv).symm
            dsimp only [lu, B, a] at hluR hbv hrm h ⊢
            rcases h with ⟨_, hloc⟩ | ⟨h0, _, _⟩ | ⟨_, h0, _⟩
            · rcases hloc with ⟨h1, _⟩ | ⟨_, hrR, hnm⟩ | ⟨h0, _⟩ | ⟨ha, h0⟩
              · omega
              · left
                refine ⟨⟨fun he => hne ?_, by omega⟩, fun ⟨_, hm⟩ => hnm (hrm ▸ hm)⟩
                have hr_eq : r.val = u.val % B := congr_arg Fin.val he
                have dv := Nat.div_add_mod v.val B; have du := Nat.div_add_mod u.val B
                dsimp only [B] at dv du hbv hrm hr_eq
                have hjb : v.val / (6 * t - 3) = u.val / (6 * t - 3) := hbv
                rw [hjb] at dv; omega
              · omega
              · right
                have hlua : lu = a := ha
                rw [ite_eq_left_iff.mpr (fun hn => absurd hlua hn), mem_singleton]
                exact Fin.ext (hrm.trans h0)
            · have : lu = 0 := by dsimp [lu]; rw [h0]; simp
              omega
            · omega
          · rintro (⟨⟨hne, hrR⟩, hnm⟩ | hb)
            · let v : Fin (k * B) := ⟨j * B + r.val, ub_mul_add_lt hj_lt r.isLt⟩
              have hv_d : v.val / B = j := ub_mul_add_div hB_pos r.isLt
              have hv_m : v.val % B = r.val := ub_mul_add_mod r.isLt
              have hv_ne : u.val ≠ v.val := by
                intro heq; apply hne; apply Fin.ext; dsimp [rlu]
                have := congr_arg (· % B) heq; rw [hv_m] at this; exact this.symm
              refine ⟨v, ⟨hv_d, hv_ne, Or.inl ⟨hv_d.symm, Or.inr (Or.inl ⟨hluR,
                by rw [hv_m]; exact hrR, fun hm => hnm ⟨hrR, hv_m ▸ hm⟩⟩)⟩⟩,
                Fin.ext hv_m⟩
            · split_ifs at hb with ha
              · have hr0 : r.val = 0 := congr_arg Fin.val (mem_singleton.mp hb)
                let v : Fin (k * B) := ⟨j * B, by nlinarith⟩
                have hv_d : v.val / B = j := by dsimp [v]; exact Nat.mul_div_cancel j hB_pos
                have hv_m : v.val % B = 0 := by dsimp [v]; exact Nat.mul_mod_left j B
                refine ⟨v, ⟨hv_d, by dsimp [v]; omega,
                  Or.inl ⟨hv_d.symm, Or.inr (Or.inr (Or.inr ⟨ha, hv_m⟩))⟩⟩,
                  Fin.ext (by dsimp; rw [hv_m, hr0])⟩
              · simp at hb
        have hmiss_sub : miss ⊆ Roff.erase rlu := by
          intro r hr
          simp only [miss, mem_filter] at hr
          refine mem_erase.mpr ⟨fun he => ?_, hr.1⟩
          rw [he] at hr; unfold isMissingP3Local at hr; dsimp [rlu] at hr; omega
        have hdisj_off : Disjoint (Roff.erase rlu \ miss)
            (if lu = a then {⟨0, by omega⟩} else ∅) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          split_ifs at h2
          · have hrR := (mem_filter.mp (mem_erase.mp (mem_sdiff.mp h1).1).2).2
            have hr0 := congr_arg Fin.val (mem_singleton.mp h2); dsimp at hr0; omega
          · simp at h2
        let q := (lu - a) / 3
        let p0 : Fin B := ⟨a + 3 * q, by omega⟩
        let p1 : Fin B := ⟨a + 3 * q + 1, by omega⟩
        let p2 : Fin B := ⟨a + 3 * q + 2, by omega⟩
        have hmiss_card : miss.card = if (lu - a) % 3 = 1 then 2 else 1 := by
          by_cases hr1 : (lu - a) % 3 = 1
          · have heqm : miss = {p0, p2} := by
              ext r
              simp only [miss, Roff, mem_filter, mem_univ, true_and, mem_insert,
                mem_singleton, Fin.ext_iff]
              unfold isMissingP3Local
              constructor
              · intro ⟨_, hm⟩; dsimp [p0, p2, q, a] at hm ⊢; omega
              · rintro (h0 | h2)
                · dsimp [p0, q, a] at h0; rw [h0]
                  have hsub : 3 * t - 3 + 3 * ((lu - (3 * t - 3)) / 3) - (3 * t - 3) =
                      3 * ((lu - (3 * t - 3)) / 3) := by omega
                  have hdiv : (3 * t - 3 + 3 * ((lu - (3 * t - 3)) / 3) - (3 * t - 3)) / 3 =
                      (lu - (3 * t - 3)) / 3 := by rw [hsub]; omega
                  exact ⟨by omega, by omega, by omega, hdiv.symm, Or.inr (by omega)⟩
                · dsimp [p2, q, a] at h2; rw [h2]
                  have hsub : 3 * t - 3 + 3 * ((lu - (3 * t - 3)) / 3) + 2 - (3 * t - 3) =
                      3 * ((lu - (3 * t - 3)) / 3) + 2 := by omega
                  have hdiv : (3 * t - 3 + 3 * ((lu - (3 * t - 3)) / 3) + 2 - (3 * t - 3)) / 3 =
                      (lu - (3 * t - 3)) / 3 := by rw [hsub]; omega
                  exact ⟨by omega, by omega, by omega, hdiv.symm, Or.inl (by omega)⟩
            have h02 : p0 ≠ p2 := fun h => by
              have := congr_arg Fin.val h; dsimp [p0, p2] at this; omega
            rw [heqm, card_pair h02, ite_eq_left_iff.mpr (fun hn => absurd hr1 hn)]
          · have heqm : miss = {p1} := by
              ext r
              simp only [miss, Roff, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
              unfold isMissingP3Local
              constructor
              · intro ⟨_, hm⟩; dsimp [p1, q, a] at hm ⊢; omega
              · intro hv; dsimp [p1, q, a] at hv
                exact ⟨by omega, by omega, by omega, by omega⟩
            rw [heqm, card_singleton, ite_eq_right_iff.mpr (fun h => absurd h hr1)]
        rw [heq_off, card_union_of_disjoint hdisj_off, card_sdiff_of_subset hmiss_sub,
          card_erase_of_mem hrlu_mem, hRcard, hmiss_card]
        simp only [hluL, ite_false]
        by_cases h1 : (lu - a) % 3 = 1 <;> by_cases h2 : lu = a <;> simp [h1, h2]
    rw [← G.card_neighborFinset_eq_degree, hnf, card_union_of_disjoint hdisj, hin, hstar]
  -- Sum the closed-form degree over all k * B vertices
  let locDeg : Fin B → ℕ := fun r =>
    if r.val < a then (a - 1) + (if r.val = 0 then 1 else 0)
    else (3 * t - 1) - (if (r.val - a) % 3 = 1 then 2 else 1) +
      (if r.val = a then 1 else 0)
  have hsum_loc : ∑ r : Fin B, locDeg r = 18 * t ^ 2 - 28 * t + 14 := by
    let Loff : Finset (Fin B) := Finset.univ.filter fun r => r.val < a
    let Roff : Finset (Fin B) := Finset.univ.filter fun r => a ≤ r.val
    have hLcard : Loff.card = a := by
      have : Loff = (Finset.range a).attach.image fun x =>
          (⟨x.1, by have := mem_range.mp x.2; omega⟩ : Fin B) := by
        ext r; simp [Loff, Fin.ext_iff]
      rw [this, card_image_of_injective _ (fun x y h =>
        Subtype.ext (congr_arg Fin.val h)), card_attach, card_range]
    have hRcard : Roff.card = 3 * t := by
      have hReq : Roff = Finset.univ.filter fun r : Fin B => ¬r.val < a := by
        ext r; simp only [Roff, mem_filter, mem_univ, true_and]; omega
      have htot : Loff.card + Roff.card = B := by
        rw [hReq, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
      omega
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Fin B => r.val < a) locDeg).symm
    have hReq : (Finset.univ.filter fun r : Fin B => ¬r.val < a) = Roff := by
      ext r; simp only [Roff, mem_filter, mem_univ, true_and]; omega
    change ∑ r : Fin B, locDeg r = ∑ r ∈ Loff, locDeg r +
      ∑ r ∈ Finset.univ.filter (fun r : Fin B => ¬r.val < a), locDeg r at hpart
    rw [hReq] at hpart
    have hsumL : ∑ r ∈ Loff, locDeg r = a * (a - 1) + 1 := by
      have hpt : ∀ r ∈ Loff, locDeg r = (a - 1) + if r = ⟨0, hB_pos⟩ then 1 else 0 := by
        intro r hr; have hrL := (mem_filter.mp hr).2
        simp [locDeg, hrL, Fin.ext_iff]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        hLcard, Finset.sum_ite_eq']
      simp [Loff, show 0 < a by omega]
    have hmid_card : (Roff.filter fun r => (r.val - a) % 3 = 1).card = t := by
      have : (Roff.filter fun r => (r.val - a) % 3 = 1) =
          (Finset.range t).attach.image fun q =>
            (⟨a + 3 * q.1 + 1, by have := mem_range.mp q.2; omega⟩ : Fin B) := by
        ext r; simp only [Roff, mem_filter, mem_univ, true_and, mem_image, mem_attach,
          Subtype.exists, mem_range, Fin.ext_iff]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨(r.val - a) / 3, by omega, by omega⟩
        · intro ⟨q, hq, hv⟩; rw [← hv]; exact ⟨by omega, by omega⟩
      rw [this, card_image_of_injective _ (fun x y h =>
        Subtype.ext (by have := congr_arg Fin.val h; dsimp at this; omega)),
        card_attach, card_range]
    have hsumR : ∑ r ∈ Roff, locDeg r = 3 * t * (3 * t - 1) - 4 * t + 1 := by
      have hpt : ∀ r ∈ Roff,
          locDeg r + (if (r.val - a) % 3 = 1 then 2 else 1) =
            (3 * t - 1) + (if r = ⟨a, by omega⟩ then 1 else 0) := by
        intro r hr; have hrR := (mem_filter.mp hr).2
        simp only [locDeg, show ¬r.val < a by omega, ite_false, Fin.ext_iff]
        split_ifs <;> omega
      have hmiss_sum : ∑ r ∈ Roff, (if (r.val - a) % 3 = 1 then 2 else 1) = 4 * t := by
        have hp : ∀ r ∈ Roff, (if (r.val - a) % 3 = 1 then 2 else 1) =
            1 + (if (r.val - a) % 3 = 1 then 1 else 0) := fun _ _ => by split_ifs <;> omega
        rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          hRcard, Finset.sum_boole, Nat.cast_id]
        omega
      have htot := Finset.sum_congr (rfl : Roff = Roff) hpt
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmiss_sum, Finset.sum_const,
        smul_eq_mul, hRcard, Finset.sum_ite_eq'] at htot
      simp only [show (⟨a, by omega⟩ : Fin B) ∈ Roff from
          mem_filter.mpr ⟨mem_univ _, le_rfl⟩,
        ite_true] at htot
      have hge1 : 4 * t ≤ 3 * t * (3 * t - 1) := by nlinarith [show 3 ≤ 3 * t - 1 by omega]
      omega
    rw [hpart, hsumL, hsumR]
    have hsq1 : a * (a - 1) = 9 * t ^ 2 - 21 * t + 12 := by
      dsimp [a]
      zify [show 3 ≤ 3 * t by omega, show 1 ≤ 3 * t - 3 by omega,
        show 21 * t ≤ 9 * t ^ 2 by nlinarith]
      ring
    have hsq2 : 3 * t * (3 * t - 1) = 9 * t ^ 2 - 3 * t := by
      zify [show 1 ≤ 3 * t by omega, show 3 * t ≤ 9 * t ^ 2 by nlinarith]
      ring
    have h4 : 4 * t ≤ 9 * t ^ 2 - 3 * t := by
      rw [← hsq2]
      calc 4 * t = t * 4 := by ring
        _ ≤ 3 * t * (3 * t - 1) := by
          have h1 : t ≤ 3 * t := by omega
          have h2 : 4 ≤ 3 * t - 1 := by omega
          exact Nat.mul_le_mul h1 h2
    have h28 : 28 * t ≤ 18 * t ^ 2 := by
      calc 28 * t ≤ (18 * t) * t := Nat.mul_le_mul_right t (by omega)
        _ = 18 * t ^ 2 := by ring
    have h21 : 21 * t ≤ 9 * t ^ 2 := by
      calc 21 * t ≤ (9 * t) * t := Nat.mul_le_mul_right t (by omega)
        _ = 9 * t ^ 2 := by ring
    have h3 : 3 * t ≤ 9 * t ^ 2 := by
      calc 3 * t ≤ (9 * t) * t := Nat.mul_le_mul_right t (by omega)
        _ = 9 * t ^ 2 := by ring
    rw [hsq1, hsq2]; omega
  have hsum_star :
      ∑ u : Fin (k * B), (if u.val = 0 then k - 1 else if u.val % B = 0 then 1 else 0) =
        2 * k - 2 := by
    let heads : Finset (Fin (k * B)) := Finset.univ.filter fun u => u.val % B = 0
    have hh_card : heads.card = k := by
      have : heads = (Finset.range k).attach.image fun j =>
          (⟨j.1 * B, by have := mem_range.mp j.2; nlinarith⟩ : Fin (k * B)) := by
        ext u; simp only [heads, mem_filter, mem_univ, true_and, mem_image, mem_attach,
          Subtype.exists, mem_range, Fin.ext_iff]
        constructor
        · intro h0
          have hj : u.val / B < k := ub_div_lt hB_pos u
          exact ⟨u.val / B, hj, by
            have d := Nat.div_add_mod u.val B; rw [h0, mul_comm] at d; omega⟩
        · rintro ⟨j, _, hu⟩; rw [← hu]; exact Nat.mul_mod_left j B
      rw [this, card_image_of_injective _ (fun x y h =>
        Subtype.ext (Nat.eq_of_mul_eq_mul_right hB_pos (congr_arg Fin.val h))),
        card_attach, card_range]
    have hv0_mem : (⟨0, hN_pos⟩ : Fin (k * B)) ∈ heads :=
      mem_filter.mpr ⟨mem_univ _, by simp⟩
    have hsum_eq :
        ∑ u : Fin (k * B), (if u.val = 0 then k - 1 else if u.val % B = 0 then 1 else 0) =
        ∑ u ∈ heads, (if u.val = 0 then k - 1 else 1) := by
      rw [← Finset.sum_subset (subset_univ heads)]
      · apply Finset.sum_congr rfl; intro u hu
        have hm := (mem_filter.mp hu).2; simp [hm]
      · intro u _ hnot
        have hm : u.val % B ≠ 0 := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hnz : u.val ≠ 0 := fun h => hm (by simp [h])
        simp [hm, hnz]
    rw [hsum_eq, ← Finset.add_sum_erase heads _ hv0_mem]
    have hrest : ∑ u ∈ heads.erase ⟨0, hN_pos⟩,
        (if u.val = 0 then k - 1 else 1) = k - 1 := by
      calc ∑ u ∈ heads.erase ⟨0, hN_pos⟩, (if u.val = 0 then k - 1 else 1)
          = ∑ _u ∈ heads.erase ⟨0, hN_pos⟩, 1 := Finset.sum_congr rfl fun u hu => by
              have hne : u.val ≠ 0 := fun h => (mem_erase.mp hu).1 (Fin.ext h)
              simp [hne]
        _ = (heads.erase ⟨0, hN_pos⟩).card := by simp
        _ = k - 1 := by rw [card_erase_of_mem hv0_mem, hh_card]
    simp only [ite_true, hrest]; omega
  have hsum_deg_loc :
      ∑ u : Fin (k * B), locDeg ⟨u.val % B, Nat.mod_lt _ hB_pos⟩ =
        k * (18 * t ^ 2 - 28 * t + 14) := by
    let e : Fin (k * B) ≃ Fin k × Fin B :=
      finProdFinEquiv.symm
    have hbij : ∑ u : Fin (k * B), locDeg ⟨u.val % B, Nat.mod_lt _ hB_pos⟩ =
        ∑ p : Fin k × Fin B, locDeg p.2 := by
      refine Finset.sum_equiv e (fun _ => by simp) (fun u _ => ?_)
      simp only [e, finProdFinEquiv_symm_apply]; congr 1
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [hsum_loc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_deg : ∑ u : Fin (k * B), G.degree u = k * (18 * t ^ 2 - 28 * t + 16) - 2 := by
    simp_rw [hdeg_eq]
    rw [Finset.sum_add_distrib, hsum_deg_loc, hsum_star]
    have h2 : 2 ≤ 2 * k := by omega
    have hsub28 : 28 * t ≤ 18 * t ^ 2 :=
      calc 28 * t ≤ (18 * t) * t := Nat.mul_le_mul_right t (by omega)
        _ = 18 * t ^ 2 := by ring
    have hge18 : 18 ≤ 18 * t ^ 2 - 28 * t + 16 := by
      have : 28 * t + 2 ≤ 18 * t ^ 2 := by
        calc 28 * t + 2 ≤ 30 * t := by omega
          _ ≤ (18 * t) * t := Nat.mul_le_mul_right t (by omega)
          _ = 18 * t ^ 2 := by ring
      omega
    have hge2 : 2 ≤ k * (18 * t ^ 2 - 28 * t + 16) :=
      le_trans (by omega : 2 ≤ 18) (Nat.mul_le_mul hk hge18)
    zify [h2, hge2]
    ring
  -- Convert exact integer sum to real avgDegree formula
  unfold avgDegree
  have hcast : ∑ u : Fin (k * B), (G.degree u : ℝ) =
      ((k * (18 * t ^ 2 - 28 * t + 16) - 2 : ℕ) : ℝ) := by norm_cast
  rw [hcast]
  have hN_posR : (0 : ℝ) < ((k * B : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
  have h1 : ((k * (18 * t ^ 2 - 28 * t + 16) - 2 : ℕ) : ℝ) =
      (k : ℝ) * (18 * (t : ℝ) ^ 2 - 28 * (t : ℝ) + 16) - 2 := by
    have hsub28 : 28 * t ≤ 18 * t ^ 2 :=
      calc 28 * t ≤ (18 * t) * t := Nat.mul_le_mul_right t (by omega)
        _ = 18 * t ^ 2 := by ring
    have hge18 : 18 ≤ 18 * t ^ 2 - 28 * t + 16 := by
      have : 28 * t + 2 ≤ 18 * t ^ 2 := by
        calc 28 * t + 2 ≤ 30 * t := by omega
          _ ≤ (18 * t) * t := Nat.mul_le_mul_right t (by omega)
          _ = 18 * t ^ 2 := by ring
      omega
    have hge2 : 2 ≤ k * (18 * t ^ 2 - 28 * t + 16) :=
      le_trans (by omega : 2 ≤ 18) (Nat.mul_le_mul hk hge18)
    rw [Nat.cast_sub hge2, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hsub28]
    push_cast; ring
  have h2 : ((3 * t - 3 : ℕ) : ℝ) = 3 * (t : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 3 * t)]; push_cast; ring
  have h3 : ((k * (t - 7) + 2 : ℕ) : ℝ) = (k : ℝ) * ((t : ℝ) - 7) + 2 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht]; push_cast; ring
  have h4 : ((k * B : ℕ) : ℝ) = (k : ℝ) * (6 * (t : ℝ) - 3) := by
    rw [Nat.cast_mul]; dsimp [B]; rw [Nat.cast_sub (by omega : 3 ≤ 6 * t)]; push_cast; ring
  rw [h1, h2, h3, h4]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (6 * (t : ℝ) - 3) ≠ 0 := by
    have : (7 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht; linarith
  have hne : (k : ℝ) * (6 * (t : ℝ) - 3) ≠ 0 := mul_ne_zero hk_ne hB_ne
  rw [div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring

/-- Quadratic form lower bound on the codimension-`2 * k` subspace where every block `L_j`
    and every block `R_j` sums to zero. -/
theorem unboundedGraph_quadForm_ge (k t : ℕ) (hk : 1 ≤ k) (ht : 7 ≤ t)
    (x : Fin (k * (6 * t - 3)) → ℝ)
    (hL0 : ∀ j : Fin k,
      ∑ u ∈ Finset.univ.filter (fun u : Fin (k * (6 * t - 3)) =>
        u.val / (6 * t - 3) = j.val ∧ u.val % (6 * t - 3) < 3 * t - 3), x u = 0)
    (hR0 : ∀ j : Fin k,
      ∑ u ∈ Finset.univ.filter (fun u : Fin (k * (6 * t - 3)) =>
        u.val / (6 * t - 3) = j.val ∧ 3 * t - 3 ≤ u.val % (6 * t - 3)), x u = 0) :
    ((3 * t - 3 : ℕ) : ℝ) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ ((unboundedGraph k t hk ht).lapMatrix ℝ *ᵥ x) := by
  classical
  let G := unboundedGraph k t hk ht
  let B := 6 * t - 3
  let a := 3 * t - 3
  have hB_pos : 0 < B := by omega
  have hq := G.lapMatrix_toLinearMap₂' ℝ x
  rw [Matrix.toLinearMap₂'_apply'] at hq
  rw [hq]
  let Lset (j : Fin k) : Finset (Fin (k * B)) :=
    Finset.univ.filter fun u => u.val / B = j.val ∧ u.val % B < a
  let Rset (j : Fin k) : Finset (Fin (k * B)) :=
    Finset.univ.filter fun u => u.val / B = j.val ∧ a ≤ u.val % B
  let Blk (j : Fin k) : Finset (Fin (k * B)) :=
    Finset.univ.filter fun u => u.val / B = j.val
  have hblk_part : ∀ j : Fin k, Blk j = Lset j ∪ Rset j := fun j => by
    ext u; simp only [Blk, Lset, Rset, mem_union, mem_filter, mem_univ, true_and]; omega
  have hblk_disjLR : ∀ j : Fin k, Disjoint (Lset j) (Rset j) := fun j => by
    rw [Finset.disjoint_left]; intro u h1 h2
    have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  have hpair_blk : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k)) Blk := by
    intro j1 _ j2 _ hne; change Disjoint (Blk j1) (Blk j2)
    rw [Finset.disjoint_left]; intro u h1 h2
    exact hne (Fin.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  have huniv_blk : (Finset.univ : Finset (Fin (k * B))) = Finset.univ.biUnion Blk := by
    ext u; simp only [Blk, mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨fun _ => ⟨⟨u.val / B, ub_div_lt hB_pos u⟩, rfl⟩, fun _ => trivial⟩
  have hLcard : ∀ j : Fin k, (Lset j).card = a := fun j => by
    have : Lset j = (Finset.range a).attach.image fun q =>
        (⟨j.val * B + q.1, ub_mul_add_lt j.isLt
          (by have := mem_range.mp q.2; omega)⟩ : Fin (k * B)) := by
      ext u; simp only [Lset, mem_filter, mem_univ, true_and, mem_image, mem_attach,
        Subtype.exists, mem_range, Fin.ext_iff]
      constructor
      · intro ⟨hd, hm⟩
        have d := Nat.div_add_mod u.val B; rw [hd, mul_comm] at d
        exact ⟨u.val % B, hm, by omega⟩
      · rintro ⟨q, hq, hu⟩; rw [← hu]
        exact ⟨ub_mul_add_div hB_pos (by omega),
               by rw [ub_mul_add_mod (by omega : q < B)]; exact hq⟩
    rw [this, card_image_of_injective _ (fun x y h =>
      Subtype.ext (by have := congr_arg Fin.val h; dsimp at this; omega)),
      card_attach, card_range]
  have hRcard : ∀ j : Fin k, (Rset j).card = 3 * t := fun j => by
    have : Rset j = (Finset.range (3 * t)).attach.image fun q =>
        (⟨j.val * B + a + q.1, by
          rw [show j.val * B + a + q.1 = j.val * B + (a + q.1) by omega]
          exact ub_mul_add_lt j.isLt (by have := mem_range.mp q.2; omega)⟩ : Fin (k * B)) := by
      ext u; simp only [Rset, mem_filter, mem_univ, true_and, mem_image, mem_attach,
        Subtype.exists, mem_range, Fin.ext_iff]
      constructor
      · intro ⟨hd, hm⟩
        have hlt := Nat.mod_lt u.val hB_pos
        have d := Nat.div_add_mod u.val B; rw [hd, mul_comm] at d
        exact ⟨u.val % B - a, by omega, by omega⟩
      · rintro ⟨q, hq, hu⟩
        rw [← hu, show j.val * B + a + q = j.val * B + (a + q) by omega]
        exact ⟨ub_mul_add_div hB_pos (by omega),
               by rw [ub_mul_add_mod (by omega : a + q < B)]; omega⟩
    rw [this, card_image_of_injective _ (fun x y h =>
      Subtype.ext (by have := congr_arg Fin.val h; dsimp at this; omega)),
      card_attach, card_range]
  have hcomplete : ∀ (S : Finset (Fin (k * B))), ∑ u ∈ S, x u = 0 →
      ∑ u ∈ S, ∑ v ∈ S, (x u - x v) ^ 2 = 2 * (S.card : ℝ) * ∑ u ∈ S, x u ^ 2 := by
    intro S hS0
    have hstep : ∀ u ∈ S, ∑ v ∈ S, (x u - x v) ^ 2 =
        (S.card : ℝ) * x u ^ 2 + ∑ v ∈ S, x v ^ 2 := by
      intro u _
      have hexp : ∀ v : Fin (k * B), (x u - x v) ^ 2 =
          x u ^ 2 - 2 * x u * x v + x v ^ 2 := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS0,
        mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]; ring
  -- Per-block lower bound: ∑_{u∈Blk j, v∈Blk j} ≥ 2 a ∑_{u∈Blk j} x_u²
  have hblk_lb : ∀ j : Fin k,
      2 * (a : ℝ) * ∑ u ∈ Blk j, x u ^ 2 ≤
      ∑ u ∈ Blk j, ∑ v ∈ Blk j, (if G.Adj u v then (x u - x v) ^ 2 else 0) := by
    intro j
    have hLsum : ∑ u ∈ Lset j, ∑ v ∈ Lset j,
        (if G.Adj u v then (x u - x v) ^ 2 else 0) = 2 * (a : ℝ) * ∑ u ∈ Lset j, x u ^ 2 := by
      have hpt : ∀ u ∈ Lset j, ∀ v ∈ Lset j,
          (if G.Adj u v then (x u - x v) ^ 2 else 0) = (x u - x v) ^ 2 := by
        intro u hu v hv
        by_cases huv : u = v
        · subst huv; simp
        · have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
          have hadj : G.Adj u v := ⟨Fin.val_ne_of_ne huv,
            Or.inl ⟨hu'.2.1.trans hv'.2.1.symm, Or.inl ⟨hu'.2.2, hv'.2.2⟩⟩⟩
          simp [hadj]
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpt u hu v hv,
        hcomplete (Lset j) (hL0 j), hLcard j]
    have hR_eq : ∑ u ∈ Rset j, ∑ v ∈ Rset j, (if G.Adj u v then (x u - x v) ^ 2 else 0) +
        ∑ u ∈ Rset j, ∑ v ∈ Rset j,
          (if isMissingP3Local t (u.val % B) (v.val % B) then (x u - x v) ^ 2 else 0) =
        ∑ u ∈ Rset j, ∑ v ∈ Rset j, (x u - x v) ^ 2 := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u hu
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v hv
      by_cases huv : u = v
      · subst huv
        have hnm : ¬isMissingP3Local t (u.val % B) (u.val % B) := by
          unfold isMissingP3Local; dsimp only; omega
        simp [hnm]
      · have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
        have hiff : G.Adj u v ↔ ¬isMissingP3Local t (u.val % B) (v.val % B) := by
          change ubAdj k t u v ↔ _; unfold ubAdj
          dsimp only [B, a] at hu' hv' ⊢
          constructor
          · intro ⟨_, h⟩
            rcases h with ⟨_, hloc⟩ | ⟨h0, _, _⟩ | ⟨_, h0, _⟩
            · rcases hloc with ⟨h1, _⟩ | ⟨_, _, hnm⟩ | ⟨h0, _⟩ | ⟨_, h0⟩
              · omega
              · exact hnm
              · omega
              · omega
            · have : u.val % (6 * t - 3) = 0 := by rw [h0]; simp
              omega
            · omega
          · intro hnm
            exact ⟨Fin.val_ne_of_ne huv, Or.inl ⟨hu'.2.1.trans hv'.2.1.symm,
              Or.inr (Or.inl ⟨hu'.2.2, hv'.2.2, hnm⟩)⟩⟩
        by_cases hm : isMissingP3Local t (u.val % B) (v.val % B) <;> simp [hiff, hm]
    -- Missing t disjoint P_3 paths inside R_j: ∑ miss ≤ 6 ∑_{R_j} x_u²
    have hp_lt : ∀ q c, q < t → c < 3 → j.val * B + a + 3 * q + c < k * B :=
      fun q c hq hc => by
        rw [show j.val * B + a + 3 * q + c = j.val * B + (a + 3 * q + c) by omega]
        exact ub_mul_add_lt j.isLt (by omega)
    let trip : ℕ → Finset (Fin (k * B)) := fun q =>
      if hq : q < t then
        {⟨j.val * B + a + 3 * q, by simpa using hp_lt q 0 hq (by omega)⟩,
         ⟨j.val * B + a + 3 * q + 1, hp_lt q 1 hq (by omega)⟩,
         ⟨j.val * B + a + 3 * q + 2, hp_lt q 2 hq (by omega)⟩}
      else ∅
    have hteq : ∀ q (hq : q < t), trip q =
        {⟨j.val * B + a + 3 * q, by simpa using hp_lt q 0 hq (by omega)⟩,
         ⟨j.val * B + a + 3 * q + 1, hp_lt q 1 hq (by omega)⟩,
         ⟨j.val * B + a + 3 * q + 2, hp_lt q 2 hq (by omega)⟩} := fun q hq => by
      change (if h : q < t then _ else ∅) = _; simp [hq]
    have hR_biU : Rset j = (Finset.range t).biUnion trip := by
      ext u; rw [mem_biUnion]; simp only [Rset, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · intro ⟨hd, hm⟩
        have hlt := Nat.mod_lt u.val hB_pos
        refine ⟨(u.val % B - a) / 3, by omega, ?_⟩
        rw [hteq _ (by omega)]; simp only [mem_insert, mem_singleton, Fin.ext_iff]
        have d := Nat.div_add_mod u.val B; rw [hd, mul_comm] at d; omega
      · rintro ⟨q, hq, hu⟩; rw [hteq q hq] at hu
        simp only [mem_insert, mem_singleton, Fin.ext_iff] at hu
        rcases hu with h | h | h <;> rw [h]
        · rw [show j.val * B + a + 3 * q = j.val * B + (a + 3 * q) by omega]
          exact ⟨ub_mul_add_div hB_pos (by omega),
            by rw [ub_mul_add_mod (by omega : a + 3 * q < B)]; omega⟩
        · rw [show j.val * B + a + 3 * q + 1 = j.val * B + (a + 3 * q + 1) by omega]
          exact ⟨ub_mul_add_div hB_pos (by omega),
            by rw [ub_mul_add_mod (by omega : a + 3 * q + 1 < B)]; omega⟩
        · rw [show j.val * B + a + 3 * q + 2 = j.val * B + (a + 3 * q + 2) by omega]
          exact ⟨ub_mul_add_div hB_pos (by omega),
            by rw [ub_mul_add_mod (by omega : a + 3 * q + 2 < B)]; omega⟩
    have ht_disj : Set.PairwiseDisjoint (Finset.range t : Set ℕ) trip := by
      intro q1 h1 q2 h2 hne
      have h1lt := mem_range.mp h1; have h2lt := mem_range.mp h2
      change Disjoint (trip q1) (trip q2)
      rw [hteq q1 h1lt, hteq q2 h2lt, Finset.disjoint_left]; intro u hu1 hu2
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at hu1 hu2; omega
    have hmiss_q : ∀ q ∈ Finset.range t,
        ∑ u ∈ trip q, ∑ v ∈ Rset j,
          (if isMissingP3Local t (u.val % B) (v.val % B) then (x u - x v) ^ 2 else 0) ≤
        6 * ∑ u ∈ trip q, x u ^ 2 := by
      intro q hqr; have hq := mem_range.mp hqr
      rw [hteq q hq]
      let p0 : Fin (k * B) := ⟨j.val * B + a + 3 * q, by simpa using hp_lt q 0 hq (by omega)⟩
      let p1 : Fin (k * B) := ⟨j.val * B + a + 3 * q + 1, hp_lt q 1 hq (by omega)⟩
      let p2 : Fin (k * B) := ⟨j.val * B + a + 3 * q + 2, hp_lt q 2 hq (by omega)⟩
      have h01 : p0 ≠ p1 := fun h => by
        have := congr_arg Fin.val h; dsimp [p0, p1] at this; omega
      have h02 : p0 ≠ p2 := fun h => by
        have := congr_arg Fin.val h; dsimp [p0, p2] at this; omega
      have h12 : p1 ≠ p2 := fun h => by
        have := congr_arg Fin.val h; dsimp [p1, p2] at this; omega
      have hp0m : p0.val % B = a + 3 * q := by
        dsimp [p0]; rw [show j.val * B + a + 3 * q = j.val * B + (a + 3 * q) by omega]
        exact ub_mul_add_mod (by omega)
      have hp1m : p1.val % B = a + 3 * q + 1 := by
        dsimp [p1]; rw [show j.val * B + a + 3 * q + 1 = j.val * B + (a + 3 * q + 1) by omega]
        exact ub_mul_add_mod (by omega)
      have hp2m : p2.val % B = a + 3 * q + 2 := by
        dsimp [p2]; rw [show j.val * B + a + 3 * q + 2 = j.val * B + (a + 3 * q + 2) by omega]
        exact ub_mul_add_mod (by omega)
      have hsubT : ({p0, p1, p2} : Finset (Fin (k * B))) ⊆ Rset j := by
        intro u hu; rw [hR_biU]; exact mem_biUnion.mpr ⟨q, hqr, by rwa [hteq q hq]⟩
      have hev_p : ∀ u ∈ ({p0, p1, p2} : Finset (Fin (k * B))),
          ∑ v ∈ Rset j,
            (if isMissingP3Local t (u.val % B) (v.val % B) then (x u - x v) ^ 2 else 0) =
          ∑ v ∈ ({p0, p1, p2} : Finset (Fin (k * B))),
            (if isMissingP3Local t (u.val % B) (v.val % B) then (x u - x v) ^ 2 else 0) := by
        intro u hu; symm; apply Finset.sum_subset hsubT; intro v hv hnot
        have hvR := (mem_filter.mp hv).2
        have hlt := Nat.mod_lt v.val hB_pos
        have hnm : ¬isMissingP3Local t (u.val % B) (v.val % B) := by
          intro hm; unfold isMissingP3Local at hm
          simp only [mem_insert, mem_singleton] at hu hnot
          have hvm : (v.val % B - a) / 3 = q := by
            rcases hu with rfl | rfl | rfl
            · rw [hp0m] at hm; dsimp [a] at hm; omega
            · rw [hp1m] at hm; dsimp [a] at hm; omega
            · rw [hp2m] at hm; dsimp [a] at hm; omega
          have hd := Nat.div_add_mod v.val B; rw [(mem_filter.mp hv).2.1, mul_comm] at hd
          have hv_eq : v = p0 ∨ v = p1 ∨ v = p2 := by
            simp only [Fin.ext_iff, p0, p1, p2]; omega
          exact hnot (by rcases hv_eq with rfl | rfl | rfl <;> simp)
        simp [hnm]
      have hrhs : 6 * ∑ u ∈ ({p0, p1, p2} : Finset (Fin (k * B))), x u ^ 2 =
          6 * (x p0 ^ 2 + x p1 ^ 2 + x p2 ^ 2) := by
        simp [Finset.sum_insert, h01, h02, h12]; ring
      rw [Finset.sum_congr rfl hev_p, hrhs]
      simp only [Finset.sum_insert (show p0 ∉ ({p1, p2} : Finset _) by simp [h01, h02]),
        Finset.sum_insert (show p1 ∉ ({p2} : Finset _) by simp [h12]), Finset.sum_singleton,
        hp0m, hp1m, hp2m]
      have hm00 : ¬isMissingP3Local t (a + 3 * q) (a + 3 * q) := by
        unfold isMissingP3Local; omega
      have hm01 : isMissingP3Local t (a + 3 * q) (a + 3 * q + 1) := by
        unfold isMissingP3Local; dsimp [a]
        exact ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
      have hm02 : ¬isMissingP3Local t (a + 3 * q) (a + 3 * q + 2) := by
        unfold isMissingP3Local; omega
      have hm10 : isMissingP3Local t (a + 3 * q + 1) (a + 3 * q) := by
        unfold isMissingP3Local; dsimp [a]
        exact ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
      have hm11 : ¬isMissingP3Local t (a + 3 * q + 1) (a + 3 * q + 1) := by
        unfold isMissingP3Local; omega
      have hm12 : isMissingP3Local t (a + 3 * q + 1) (a + 3 * q + 2) := by
        unfold isMissingP3Local; dsimp [a]
        exact ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
      have hm20 : ¬isMissingP3Local t (a + 3 * q + 2) (a + 3 * q) := by
        unfold isMissingP3Local; omega
      have hm21 : isMissingP3Local t (a + 3 * q + 2) (a + 3 * q + 1) := by
        unfold isMissingP3Local; dsimp [a]
        exact ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
      have hm22 : ¬isMissingP3Local t (a + 3 * q + 2) (a + 3 * q + 2) := by
        unfold isMissingP3Local; omega
      simp only [hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22, ite_true, ite_false]
      nlinarith [sq_nonneg (x p0 + x p1 + x p2), sq_nonneg (x p0 - x p2)]
    have hmiss_ub : ∑ u ∈ Rset j, ∑ v ∈ Rset j,
        (if isMissingP3Local t (u.val % B) (v.val % B) then (x u - x v) ^ 2 else 0) ≤
        6 * ∑ u ∈ Rset j, x u ^ 2 := by
      let g : Fin (k * B) → ℝ := fun u => ∑ v ∈ Rset j,
        (if isMissingP3Local t (u.val % B) (v.val % B) then (x u - x v) ^ 2 else 0)
      have hg : ∑ u ∈ Rset j, g u = ∑ q ∈ Finset.range t, ∑ u ∈ trip q, g u := by
        rw [show ∑ u ∈ Rset j, g u =
              ∑ u ∈ (Finset.range t).biUnion trip, g u by rw [hR_biU],
          Finset.sum_biUnion ht_disj]
      have hsq : ∑ u ∈ Rset j, x u ^ 2 =
          ∑ q ∈ Finset.range t, ∑ u ∈ trip q, x u ^ 2 := by
        rw [show ∑ u ∈ Rset j, x u ^ 2 =
              ∑ u ∈ (Finset.range t).biUnion trip, x u ^ 2 by rw [hR_biU],
          Finset.sum_biUnion ht_disj]
      calc ∑ u ∈ Rset j, g u
          = ∑ q ∈ Finset.range t, ∑ u ∈ trip q, g u := hg
        _ ≤ ∑ q ∈ Finset.range t, 6 * ∑ u ∈ trip q, x u ^ 2 := Finset.sum_le_sum hmiss_q
        _ = 6 * ∑ u ∈ Rset j, x u ^ 2 := by rw [← Finset.mul_sum, ← hsq]
    have hR_comp := hcomplete (Rset j) (hR0 j)
    rw [hRcard j] at hR_comp
    have haR : (a : ℝ) = 3 * (t : ℝ) - 3 := by
      dsimp [a]; rw [Nat.cast_sub (by omega : 3 ≤ 3 * t)]; push_cast; ring
    have hRsum_lb : 2 * (a : ℝ) * ∑ u ∈ Rset j, x u ^ 2 ≤
        ∑ u ∈ Rset j, ∑ v ∈ Rset j, (if G.Adj u v then (x u - x v) ^ 2 else 0) := by
      rw [haR]; push_cast at hR_comp; linarith
    have hdropLR :
        ∑ u ∈ Lset j, ∑ v ∈ Lset j, (if G.Adj u v then (x u - x v) ^ 2 else 0) +
        ∑ u ∈ Rset j, ∑ v ∈ Rset j, (if G.Adj u v then (x u - x v) ^ 2 else 0) ≤
        ∑ u ∈ Blk j, ∑ v ∈ Blk j, (if G.Adj u v then (x u - x v) ^ 2 else 0) := by
      rw [hblk_part j, Finset.sum_union (hblk_disjLR j)]
      apply add_le_add
      · apply Finset.sum_le_sum; intro u _
        rw [Finset.sum_union (hblk_disjLR j)]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      · apply Finset.sum_le_sum; intro u _
        rw [Finset.sum_union (hblk_disjLR j)]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have hsq_split : ∑ u ∈ Blk j, x u ^ 2 =
        ∑ u ∈ Lset j, x u ^ 2 + ∑ u ∈ Rset j, x u ^ 2 := by
      rw [hblk_part j, Finset.sum_union (hblk_disjLR j)]
    rw [hsq_split]; linarith
  -- Sum over all k blocks, drop star bridges
  have hdrop_blk :
      ∑ j : Fin k, ∑ u ∈ Blk j, ∑ v ∈ Blk j,
        (if G.Adj u v then (x u - x v) ^ 2 else 0) ≤
      ∑ u : Fin (k * B), ∑ v : Fin (k * B), (if G.Adj u v then (x u - x v) ^ 2 else 0) := by
    have hrhs_eq : ∑ u : Fin (k * B), ∑ v : Fin (k * B),
        (if G.Adj u v then (x u - x v) ^ 2 else 0) =
        ∑ j : Fin k, ∑ u ∈ Blk j, ∑ v : Fin (k * B),
          (if G.Adj u v then (x u - x v) ^ 2 else 0) := by
      let f : Fin (k * B) → ℝ := fun u =>
        ∑ v : Fin (k * B), (if G.Adj u v then (x u - x v) ^ 2 else 0)
      change ∑ u : Fin (k * B), f u = ∑ j : Fin k, ∑ u ∈ Blk j, f u
      rw [show ∑ u : Fin (k * B), f u = ∑ u ∈ Finset.univ.biUnion Blk, f u by rw [huniv_blk],
        Finset.sum_biUnion hpair_blk]
    rw [hrhs_eq]
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro u _
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ (Blk j))
      fun _ _ _ => by split_ifs <;> positivity
  have hxx_split : x ⬝ᵥ x = ∑ j : Fin k, ∑ u ∈ Blk j, x u ^ 2 := by
    unfold dotProduct; conv_lhs => rw [huniv_blk]
    rw [Finset.sum_biUnion hpair_blk]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro u _; ring
  have htot : 2 * (a : ℝ) * (x ⬝ᵥ x) ≤
      ∑ u : Fin (k * B), ∑ v : Fin (k * B), (if G.Adj u v then (x u - x v) ^ 2 else 0) := by
    calc 2 * (a : ℝ) * (x ⬝ᵥ x)
        = ∑ j : Fin k, 2 * (a : ℝ) * ∑ u ∈ Blk j, x u ^ 2 := by
            rw [hxx_split, Finset.mul_sum]
      _ ≤ ∑ j : Fin k, ∑ u ∈ Blk j, ∑ v ∈ Blk j,
            (if G.Adj u v then (x u - x v) ^ 2 else 0) := Finset.sum_le_sum fun j _ => hblk_lb j
      _ ≤ _ := hdrop_blk
  linarith

/-- **Linearly Diverging Violation Theorem**:
    For every `k ≥ 1` and `t ≥ 7`, `H_{k, t}` satisfies
    `LE(H_{k, t}) - 2 * (n - α(H_{k, t})) < -((4 * k * (t - 7) + 8) / (6 * t - 3))`. -/
theorem cazenave_n2b_unbounded_linear (k t : ℕ) (hk : 1 ≤ k) (ht : 7 ≤ t) :
    let G := unboundedGraph k t hk ht
    G.Connected ∧ indepNumber G = 3 * k ∧
      laplacianEnergy G - 2 * (((k * (6 * t - 3) : ℕ) : ℝ) - (indepNumber G : ℝ)) <
        -(((4 * k * (t - 7) + 8 : ℕ) : ℝ) / ((6 * t - 3 : ℕ) : ℝ)) := by
  let G := unboundedGraph k t hk ht
  have hconn := unboundedGraph_connected k t hk ht
  have halpha := unboundedGraph_indepNumber k t hk ht
  have havg := unboundedGraph_avgDegree_le k t hk ht
  let T : (Fin (k * (6 * t - 3)) → ℝ) →ₗ[ℝ] (Fin (2 * k) → ℝ) := {
    toFun := fun x i =>
      let j := i.val / 2
      if i.val % 2 = 0 then
        ∑ u ∈ Finset.univ.filter (fun u : Fin (k * (6 * t - 3)) =>
          u.val / (6 * t - 3) = j ∧ u.val % (6 * t - 3) < 3 * t - 3), x u
      else
        ∑ u ∈ Finset.univ.filter (fun u : Fin (k * (6 * t - 3)) =>
          u.val / (6 * t - 3) = j ∧ 3 * t - 3 ≤ u.val % (6 * t - 3)), x u
    map_add' := fun x y => by
      ext i; simp only [Pi.add_apply]; split_ifs <;> rw [Finset.sum_add_distrib]
    map_smul' := fun c x => by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> rw [Finset.mul_sum]
  }
  have havg_le : avgDegree G ≤ ((3 * t - 3 : ℕ) : ℝ) := by
    rw [havg]
    exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hlt := laplacianEnergy_lt_two_mul_codim_mul_avgDegree
    (le_trans (by omega : 2 ≤ 6 * t - 3) (Nat.le_mul_of_pos_left _ (by omega)))
    (by omega) G hconn T (fun x hx => by
      have hL : ∀ j : Fin k,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (k * (6 * t - 3)) =>
            u.val / (6 * t - 3) = j.val ∧ u.val % (6 * t - 3) < 3 * t - 3), x u = 0 := by
        intro j
        have hi := congr_fun hx ⟨2 * j.val, by omega⟩
        have hd : (2 * j.val) / 2 = j.val := by omega
        have hm : (2 * j.val) % 2 = 0 := by omega
        simpa [T, hd, hm] using hi
      have hR : ∀ j : Fin k,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (k * (6 * t - 3)) =>
            u.val / (6 * t - 3) = j.val ∧ 3 * t - 3 ≤ u.val % (6 * t - 3)), x u = 0 := by
        intro j
        have hi := congr_fun hx ⟨2 * j.val + 1, by omega⟩
        have hd : (2 * j.val + 1) / 2 = j.val := by omega
        have hm : (2 * j.val + 1) % 2 = 1 := by omega
        simpa [T, hd, hm] using hi
      have hq := unboundedGraph_quadForm_ge k t hk ht x hL hR
      have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun u _ => mul_self_nonneg (x u)
      exact le_trans (mul_le_mul_of_nonneg_right havg_le hnn) hq)
  refine ⟨hconn, halpha, ?_⟩
  rw [halpha]; rw [havg] at hlt
  have h1 : ((k * (6 * t - 3) : ℕ) : ℝ) = (k : ℝ) * (6 * (t : ℝ) - 3) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 6 * t)]; push_cast; ring
  have h2 : ((3 * t - 3 : ℕ) : ℝ) = 3 * (t : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 3 * t)]; push_cast; ring
  have h3 : ((k * (t - 7) + 2 : ℕ) : ℝ) = (k : ℝ) * ((t : ℝ) - 7) + 2 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht]; push_cast; ring
  have h4 : ((4 * k * (t - 7) + 8 : ℕ) : ℝ) = 4 * (k : ℝ) * ((t : ℝ) - 7) + 8 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht]; push_cast; ring
  have h5 : ((6 * t - 3 : ℕ) : ℝ) = 6 * (t : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 6 * t)]; push_cast; ring
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (6 * (t : ℝ) - 3) ≠ 0 := by
    have : (7 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht; linarith
  have hident : 2 * ((2 * k : ℕ) : ℝ) *
      (((3 * t - 3 : ℕ) : ℝ) -
        ((k * (t - 7) + 2 : ℕ) : ℝ) / ((k * (6 * t - 3) : ℕ) : ℝ)) -
      2 * (((k * (6 * t - 3) : ℕ) : ℝ) - ((3 * k : ℕ) : ℝ)) =
      -(((4 * k * (t - 7) + 8 : ℕ) : ℝ) / ((6 * t - 3 : ℕ) : ℝ)) := by
    rw [h1, h2, h3, h4, h5]; push_cast; field_simp [hk_ne, hB_ne]; ring
  linarith

/-- **Unbounded Violation of Cazenave's Conjecture `C5-N2b`**:
    For every real `M`, there exists a connected simple graph `G` with
    `LE(G) - 2 * (n - α(G)) < -M`. -/
theorem cazenave_n2b_unbounded (M : ℝ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ laplacianEnergy G - 2 * ((n : ℝ) - (indepNumber G : ℝ)) < -M := by
  let k : ℕ := max 1 (Nat.ceil (3 * max M 0))
  have hk : 1 ≤ k := le_max_left _ _
  have hlin := cazenave_n2b_unbounded_linear k 14 hk (by omega)
  refine ⟨k * (6 * 14 - 3), unboundedGraph k 14 hk (by omega),
    decRel_unboundedGraph k 14 hk (by omega), hlin.1, ?_⟩
  have hceil : 3 * max M 0 ≤ (k : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (3 * max M 0)))
  have hM : M ≤ max M 0 := le_max_left M 0
  have hbd : -(((4 * k * (14 - 7) + 8 : ℕ) : ℝ) / ((6 * 14 - 3 : ℕ) : ℝ)) ≤ -M := by
    norm_num; linarith
  exact lt_of_lt_of_le hlin.2.2 hbd

end UnboundedFamily

end LaplacianEnergyUnbounded

end
