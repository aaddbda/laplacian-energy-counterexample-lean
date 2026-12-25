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
# Infinite Family of Counterexamples to the Laplacian Energy–Independence Number Conjecture

This module formally disproves Cazenave's conjecture (`arXiv:2611.03879v2`, Table 1 #40)
that every finite connected simple graph `G` satisfies
$$\operatorname{LE}(G) = \sum_{i=1}^n |\mu_i - \bar{d}| \ge 2(n - \alpha(G)).$$

For every integer `t ≥ 5`, define `G_t := counterexampleGraph t ht` on `n = 6 * t - 3` vertices
by joining a clique `K_{3t - 3}` to `K_{3t} - t · P_3` via a single bridge edge. Then:
1. `G_t` is connected.
2. `indepNumber G_t = 3` (witnessed by a 3-vertex independent set and a 3-clique cover).
3. `avgDegree G_t = (18 t² - 28 t + 14) / (6 t - 3) ≤ 3 t - 3`.
4. On the codimension-2 subspace `{x | ∑_{v ∈ L} x v = 0 ∧ ∑_{v ∈ R} x v = 0}`,
   `xᵀ L(G_t) x ≥ (3 t - 3) ‖x‖² ≥ avgDegree G_t · ‖x‖²`.
5. Consequently at most 2 eigenvalues of `L(G_t)` lie below `avgDegree G_t`, and since `G_t` is
   connected at most 1 eigenvalue is `0`, yielding
   `laplacianEnergy G_t < 4 * avgDegree G_t ≤ 12 t - 12 = 2 * (n - indepNumber G_t)`.

Zero floating-point arithmetic, zero Sturm sequences, and zero `native_decide` are used.
-/

public section

namespace RouteC

open SimpleGraph Finset Matrix

section Definitions

variable {n : ℕ}

/-- Average degree `d̄(G) = (∑_v deg(v)) / n` of a simple graph on `Fin n`. -/
noncomputable def avgDegree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (∑ v : Fin n, (G.degree v : ℝ)) / (n : ℝ)

/-- Laplacian energy `LE(G) = ∑_i |μ_i - d̄(G)|` using the real symmetric spectrum of `L(G)`. -/
noncomputable def laplacianEnergy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin n, |(G.isHermitian_lapMatrix (R := ℝ)).eigenvalues i - avgDegree G|

/-- Predicate stating that `S` is an independent set of `G`. -/
def IsIndepSet (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- Independence number `α(G)`: maximum cardinality of an independent set of `G`. -/
noncomputable def indepNumber (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset (Fin n) => IsIndepSet G S).sup Finset.card

end Definitions

section SpectralUpperBound

variable {n : ℕ}

private lemma sum_abs_eq_two_sum_neg {α : Type*} [Fintype α]
    (y : α → ℝ) (hsum : ∑ i : α, y i = 0) :
    ∑ i : α, |y i| = 2 * ∑ i ∈ Finset.univ.filter (fun i => y i < 0), (- y i) := by
  let Neg := Finset.univ.filter fun i : α => y i < 0
  let NonNeg := Finset.univ.filter fun i : α => ¬ y i < 0
  have hsplit_abs : ∑ i : α, |y i| = ∑ i ∈ Neg, |y i| + ∑ i ∈ NonNeg, |y i| :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => y i < 0) (fun i => |y i|)).symm
  have hsplit_y : ∑ i : α, y i = ∑ i ∈ Neg, y i + ∑ i ∈ NonNeg, y i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => y i < 0) y).symm
  have hneg : ∑ i ∈ Neg, |y i| = ∑ i ∈ Neg, (- y i) := by
    apply Finset.sum_congr rfl; intro i hi
    exact abs_of_neg (Finset.mem_filter.mp hi).2
  have hpos : ∑ i ∈ NonNeg, |y i| = ∑ i ∈ NonNeg, y i := by
    apply Finset.sum_congr rfl; intro i hi
    exact abs_of_nonneg (not_lt.mp (Finset.mem_filter.mp hi).2)
  have hneg_sum : ∑ i ∈ Neg, (- y i) = - ∑ i ∈ Neg, y i := by simp [Finset.sum_neg_distrib]
  linarith

private lemma exists_nonzero_ker_2x3 (a1 a2 a3 b1 b2 b3 : ℝ) :
    ∃ c1 c2 c3 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧
      a1 * c1 + a2 * c2 + a3 * c3 = 0 ∧
      b1 * c1 + b2 * c2 + b3 * c3 = 0 := by
  let d1 := a2 * b3 - a3 * b2
  let d2 := a3 * b1 - a1 * b3
  let d3 := a1 * b2 - a2 * b1
  by_cases h1 : d1 ≠ 0
  · exact ⟨d1, d2, d3, Or.inl h1, by dsimp [d1, d2, d3]; ring, by dsimp [d1, d2, d3]; ring⟩
  by_cases h2 : d2 ≠ 0
  · exact ⟨d1, d2, d3, Or.inr (Or.inl h2),
      by dsimp [d1, d2, d3]; ring, by dsimp [d1, d2, d3]; ring⟩
  by_cases h3 : d3 ≠ 0
  · exact ⟨d1, d2, d3, Or.inr (Or.inr h3),
      by dsimp [d1, d2, d3]; ring, by dsimp [d1, d2, d3]; ring⟩
  push Not at h1 h2 h3
  by_cases ha1 : a1 ≠ 0
  · exact ⟨-a2, a1, 0, Or.inr (Or.inl ha1), by ring, by dsimp [d3] at h3; linarith⟩
  by_cases ha2 : a2 ≠ 0
  · exact ⟨a2, -a1, 0, Or.inl ha2, by ring, by dsimp [d3] at h3; linarith⟩
  by_cases ha3 : a3 ≠ 0
  · exact ⟨a3, 0, -a1, Or.inl ha3, by ring, by dsimp [d2] at h2; linarith⟩
  push Not at ha1 ha2 ha3
  rw [ha1, ha2, ha3]
  by_cases hb1 : b1 ≠ 0
  · exact ⟨-b2, b1, 0, Or.inr (Or.inl hb1), by ring, by ring⟩
  by_cases hb2 : b2 ≠ 0
  · exact ⟨b2, -b1, 0, Or.inl hb2, by ring, by ring⟩
  push Not at hb1 hb2
  exact ⟨1, 0, 0, Or.inl one_ne_zero, by ring, by rw [hb1]; ring⟩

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

/-- General spectral upper bound: if `G` is connected (`2 ≤ n`) and
    `xᵀ L x ≥ d̄(G) ‖x‖²` on the common kernel of two linear functionals `f₁, f₂`,
    then `LE(G) < 4 * d̄(G)`. -/
theorem laplacianEnergy_lt_four_mul_avgDegree
    (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (f1 f2 : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hquad : ∀ x : Fin n → ℝ, f1 x = 0 → f2 x = 0 →
      avgDegree G * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) :
    laplacianEnergy G < 4 * avgDegree G := by
  let hH : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix (R := ℝ)
  let ev : Fin n → ℝ := hH.eigenvalues
  let d : ℝ := avgDegree G
  let v : Fin n → (Fin n → ℝ) := fun i k => hH.eigenvectorBasis i k
  have hv_eig : ∀ i : Fin n, G.lapMatrix ℝ *ᵥ v i = ev i • v i := fun i => by
    simpa [v, ev] using hH.mulVec_eigenvectorBasis i
  have hv_self : ∀ i : Fin n, v i ⬝ᵥ v i = 1 := fun i => dotProduct_eigvec_self hH i
  have hv_orth : ∀ i j : Fin n, i ≠ j → v i ⬝ᵥ v j = 0 :=
    fun i j hne => dotProduct_eigvec_ne hH hne
  -- Step 1: all eigenvalues are nonnegative (from quadratic form formula)
  have hev_nonneg : ∀ i : Fin n, 0 ≤ ev i := by
    intro i
    have hq := G.lapMatrix_toLinearMap₂' ℝ (v i)
    rw [Matrix.toLinearMap₂'_apply', hv_eig i, dotProduct_smul, smul_eq_mul,
      hv_self i, mul_one] at hq
    rw [hq]
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by
      split_ifs <;> positivity
  -- Step 2: average degree is strictly positive (since connected and n ≥ 2)
  have hd_pos : 0 < d := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hex_adj : ∃ w : Fin n, G.Adj ⟨0, by omega⟩ w := by
      have hreach : ∀ a b : Fin n, a ≠ b → ∃ w : Fin n, G.Adj a w := by
        intro a b hab
        obtain ⟨p⟩ := hconn a b
        cases p with
        | nil => exact absurd rfl hab
        | cons hadj _ => exact ⟨_, hadj⟩
      exact hreach _ _ h01
    obtain ⟨w, hadj⟩ := hex_adj
    have hdeg_pos : 0 < G.degree ⟨0, by omega⟩ := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset _ _).mpr hadj⟩
    have hsum_pos : 0 < ∑ u : Fin n, (G.degree u : ℝ) := by
      have hle : (G.degree ⟨0, by omega⟩ : ℝ) ≤ ∑ u : Fin n, (G.degree u : ℝ) :=
        Finset.single_le_sum (fun u _ => Nat.cast_nonneg (G.degree u)) (Finset.mem_univ _)
      linarith [Nat.cast_pos (α := ℝ).mpr hdeg_pos]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hsum_pos hn_pos
  -- Step 3: ∑ (ev i - d) = 0
  have hsum_zero : ∑ i : Fin n, (ev i - d) = 0 := by
    have htr : Matrix.trace (G.lapMatrix ℝ) = ∑ i : Fin n, ev i := by
      simpa [ev] using hH.trace_eq_sum_eigenvalues
    have htr_deg : Matrix.trace (G.lapMatrix ℝ) = ∑ u : Fin n, (G.degree u : ℝ) := by
      simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    have hnd : (n : ℝ) * d = ∑ u : Fin n, (G.degree u : ℝ) := by
      dsimp [d, avgDegree]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hsub : ∑ i : Fin n, (ev i - d) = (∑ i : Fin n, ev i) - ∑ _i : Fin n, d := by
      simp [Finset.sum_sub_distrib]
    rw [hsub, ← htr, htr_deg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  -- Step 4: LE(G) = 2 * ∑_{ev i < d} (d - ev i)
  let S_lt : Finset (Fin n) := Finset.univ.filter fun i => ev i < d
  have hLE_eq : laplacianEnergy G = 2 * ∑ i ∈ S_lt, (d - ev i) := by
    have h := sum_abs_eq_two_sum_neg (fun i : Fin n => ev i - d) hsum_zero
    have hf : Finset.univ.filter (fun i : Fin n => ev i - d < 0) = S_lt := by
      ext i
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro <;> linarith
    rw [hf] at h
    unfold laplacianEnergy
    change ∑ i : Fin n, |ev i - d| = 2 * ∑ i ∈ S_lt, (d - ev i)
    rw [h]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  -- Step 5: S_lt.card ≤ 2
  have hcard_le2 : S_lt.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ S_lt.card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨i1, i2, i3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have hi1 : ev i1 < d := (Finset.mem_filter.mp (hTsub (hTeq ▸ by simp))).2
    have hi2 : ev i2 < d := (Finset.mem_filter.mp (hTsub (hTeq ▸ by simp))).2
    have hi3 : ev i3 < d := (Finset.mem_filter.mp (hTsub (hTeq ▸ by simp))).2
    obtain ⟨c1, c2, c3, hne, hf1z, hf2z⟩ :=
      exists_nonzero_ker_2x3 (f1 (v i1)) (f1 (v i2)) (f1 (v i3))
                             (f2 (v i1)) (f2 (v i2)) (f2 (v i3))
    let x : Fin n → ℝ := c1 • v i1 + c2 • v i2 + c3 • v i3
    have hfx1 : f1 x = 0 := by
      dsimp [x]; simp only [map_add, map_smul, smul_eq_mul]; linarith
    have hfx2 : f2 x = 0 := by
      dsimp [x]; simp only [map_add, map_smul, smul_eq_mul]; linarith
    have hxx : x ⬝ᵥ x = c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := by
      dsimp [x]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv_self, hv_orth i1 i2 h12, hv_orth i2 i1 h12.symm,
        hv_orth i1 i3 h13, hv_orth i3 i1 h13.symm,
        hv_orth i2 i3 h23, hv_orth i3 i2 h23.symm]
      ring
    have hxLx : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
        c1 ^ 2 * ev i1 + c2 ^ 2 * ev i2 + c3 ^ 2 * ev i3 := by
      have hLx : G.lapMatrix ℝ *ᵥ x =
          (c1 * ev i1) • v i1 + (c2 * ev i2) • v i2 + (c3 * ev i3) • v i3 := by
        dsimp [x]
        simp only [mulVec_add, mulVec_smul, hv_eig, smul_smul]
      rw [hLx]
      dsimp [x]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv_self, hv_orth i1 i2 h12, hv_orth i2 i1 h12.symm,
        hv_orth i1 i3 h13, hv_orth i3 i1 h13.symm,
        hv_orth i2 i3 h23, hv_orth i3 i2 h23.symm]
      ring
    have hge := hquad x hfx1 hfx2
    rw [hxx, hxLx] at hge
    have hs1 : 0 ≤ c1 ^ 2 * (d - ev i1) := mul_nonneg (sq_nonneg _) (by linarith)
    have hs2 : 0 ≤ c2 ^ 2 * (d - ev i2) := mul_nonneg (sq_nonneg _) (by linarith)
    have hs3 : 0 ≤ c3 ^ 2 * (d - ev i3) := mul_nonneg (sq_nonneg _) (by linarith)
    have hsome : 0 < c1 ^ 2 * (d - ev i1) + c2 ^ 2 * (d - ev i2) + c3 ^ 2 * (d - ev i3) := by
      rcases hne with h | h | h
      · have : 0 < c1 ^ 2 * (d - ev i1) := mul_pos (sq_pos_of_ne_zero h) (by linarith); linarith
      · have : 0 < c2 ^ 2 * (d - ev i2) := mul_pos (sq_pos_of_ne_zero h) (by linarith); linarith
      · have : 0 < c3 ^ 2 * (d - ev i3) := mul_pos (sq_pos_of_ne_zero h) (by linarith); linarith
    linarith
  -- Step 6: at most one zero eigenvalue (by connectivity)
  have hnot_both_zero : ∀ i j : Fin n, i ≠ j → 0 < ev i + ev j := by
    intro i j hne
    by_contra hle
    have hi0 : ev i = 0 := by linarith [hev_nonneg i, hev_nonneg j]
    have hj0 : ev j = 0 := by linarith [hev_nonneg i, hev_nonneg j]
    have hconst : ∀ k : Fin n, ev k = 0 → ∀ u w : Fin n, v k u = v k w := by
      intro k hk
      have hq0 : (∑ u : Fin n, ∑ w : Fin n,
          if G.Adj u w then (v k u - v k w) ^ 2 else 0) = 0 := by
        have h := G.lapMatrix_toLinearMap₂' ℝ (v k)
        have hlhs : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) (v k) (v k) = 0 := by
          rw [Matrix.toLinearMap₂'_apply', hv_eig k, hk, zero_smul, dotProduct_zero]
        rw [hlhs] at h; linarith
      have hadj_eq : ∀ u w : Fin n, G.Adj u w → v k u = v k w := by
        intro u w hadj
        have h1 : ∀ a ∈ (Finset.univ : Finset (Fin n)),
            ∑ b : Fin n, (if G.Adj a b then (v k a - v k b) ^ 2 else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
            Finset.sum_nonneg fun b _ => by split_ifs <;> positivity).mp hq0
        have h2 : ∀ b ∈ (Finset.univ : Finset (Fin n)),
            (if G.Adj u b then (v k u - v k b) ^ 2 else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by split_ifs <;> positivity).mp
            (h1 u (Finset.mem_univ u))
        have hterm0 := h2 w (Finset.mem_univ w)
        simp only [hadj, ite_true] at hterm0
        linarith [sq_eq_zero_iff.mp hterm0]
      intro u w
      obtain ⟨p⟩ := hconn u w
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hadj_eq _ _ h).trans ih
    let u0 : Fin n := ⟨0, by omega⟩
    have hc1 := hconst i hi0
    have hc2 := hconst j hj0
    have hsi : (n : ℝ) * (v i u0) ^ 2 = 1 := by
      have h := hv_self i
      have : v i ⬝ᵥ v i = ∑ _u : Fin n, (v i u0) ^ 2 := by
        unfold dotProduct; apply Finset.sum_congr rfl; intro u _; rw [hc1 u u0]; ring
      rw [this] at h; simpa using h
    have hsj : (n : ℝ) * (v j u0) ^ 2 = 1 := by
      have h := hv_self j
      have : v j ⬝ᵥ v j = ∑ _u : Fin n, (v j u0) ^ 2 := by
        unfold dotProduct; apply Finset.sum_congr rfl; intro u _; rw [hc2 u u0]; ring
      rw [this] at h; simpa using h
    have horth : (n : ℝ) * (v i u0 * v j u0) = 0 := by
      have h := hv_orth i j hne
      have : v i ⬝ᵥ v j = ∑ _u : Fin n, v i u0 * v j u0 := by
        unfold dotProduct; apply Finset.sum_congr rfl; intro u _; rw [hc1 u u0, hc2 u u0]
      rw [this] at h; simpa using h
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod : v i u0 * v j u0 = 0 := (mul_eq_zero.mp horth).resolve_left hn_pos.ne'
    rcases mul_eq_zero.mp hprod with hvi0 | hvj0
    · rw [hvi0] at hsi; norm_num at hsi
    · rw [hvj0] at hsj; norm_num at hsj
  -- Step 7: conclude LE(G) < 4 * d
  rw [hLE_eq]
  rcases (show S_lt.card = 0 ∨ S_lt.card = 1 ∨ S_lt.card = 2 by omega) with hc0 | hc1 | hc2
  · rw [Finset.card_eq_zero.mp hc0]; simp; linarith
  · obtain ⟨i1, hi1⟩ := Finset.card_eq_one.mp hc1
    rw [hi1, Finset.sum_singleton]; linarith [hev_nonneg i1]
  · obtain ⟨i1, i2, hne, hpair⟩ := Finset.card_eq_two.mp hc2
    rw [hpair, Finset.sum_pair hne]
    linarith [hnot_both_zero i1 i2 hne]

end SpectralUpperBound

section CounterexampleFamily

/-- Missing `P_3` edge relation inside the right block `R` (manifestly symmetric). -/
def isMissingP3Prop (t u v : ℕ) : Prop :=
  let a := 3 * t - 3
  a ≤ u ∧ a ≤ v ∧ (u - a) / 3 = (v - a) / 3 ∧
    ((u - a) + 1 = v - a ∨ (v - a) + 1 = u - a)

instance dec_isMissingP3Prop (t u v : ℕ) : Decidable (isMissingP3Prop t u v) :=
  inferInstanceAs (Decidable (3 * t - 3 ≤ u ∧ 3 * t - 3 ≤ v ∧
    (u - (3 * t - 3)) / 3 = (v - (3 * t - 3)) / 3 ∧
    ((u - (3 * t - 3)) + 1 = v - (3 * t - 3) ∨ (v - (3 * t - 3)) + 1 = u - (3 * t - 3))))

/-- Adjacency relation for `G_t = K_{3t - 3} — (K_{3t} - t · P_3)` on `Fin (6 * t - 3)`. -/
def ceAdj (t : ℕ) (u v : Fin (6 * t - 3)) : Prop :=
  let a := 3 * t - 3
  u.val ≠ v.val ∧
    ((u.val < a ∧ v.val < a) ∨
     (a ≤ u.val ∧ a ≤ v.val ∧ ¬isMissingP3Prop t u.val v.val) ∨
     (u.val = 0 ∧ v.val = a) ∨ (u.val = a ∧ v.val = 0))

instance dec_ceAdj (t : ℕ) (u v : Fin (6 * t - 3)) : Decidable (ceAdj t u v) :=
  inferInstanceAs (Decidable (u.val ≠ v.val ∧
    ((u.val < 3 * t - 3 ∧ v.val < 3 * t - 3) ∨
     (3 * t - 3 ≤ u.val ∧ 3 * t - 3 ≤ v.val ∧ ¬isMissingP3Prop t u.val v.val) ∨
     (u.val = 0 ∧ v.val = 3 * t - 3) ∨ (u.val = 3 * t - 3 ∧ v.val = 0))))

/-- The infinite counterexample family `G_t = K_{3t - 3} — (K_{3t} - t · P_3)`. -/
def counterexampleGraph (t : ℕ) (_ht : 5 ≤ t) : SimpleGraph (Fin (6 * t - 3)) where
  Adj := ceAdj t
  symm := ⟨fun u v h => by
    unfold ceAdj isMissingP3Prop at h ⊢
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with hL | ⟨huR, hvR, hnm⟩ | hb1 | hb2
    · left; exact hL.symm
    · right; left; exact ⟨hvR, huR, fun hm => hnm ⟨huR, hvR, hm.2.2.1.symm, hm.2.2.2.symm⟩⟩
    · right; right; right; exact hb1.symm
    · right; right; left; exact hb2.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance decRel_counterexampleGraph (t : ℕ) (ht : 5 ≤ t) :
    DecidableRel (counterexampleGraph t ht).Adj :=
  fun u v => inferInstanceAs (Decidable (ceAdj t u v))

/-- `counterexampleGraph t ht` is connected for all `t ≥ 5`. -/
theorem counterexampleGraph_connected (t : ℕ) (ht : 5 ≤ t) :
    (counterexampleGraph t ht).Connected := by
  let G := counterexampleGraph t ht
  let a := 3 * t - 3
  let v0 : Fin (6 * t - 3) := ⟨0, by omega⟩
  let va : Fin (6 * t - 3) := ⟨a, by omega⟩
  let vb : Fin (6 * t - 3) := ⟨a + 3, by omega⟩
  have hbridge : G.Adj v0 va :=
    ⟨by dsimp [v0, va, a]; omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hto_va : ∀ u : Fin (6 * t - 3), a ≤ u.val → G.Reachable va u := by
    intro u hu
    by_cases hq : (u.val - a) / 3 = 0
    · by_cases hu0 : u.val = a
      · have : u = va := Fin.ext hu0; rw [this]
      · have h1 : G.Adj va vb := by
          refine ⟨by dsimp [va, vb]; omega,
            Or.inr (Or.inl ⟨le_rfl, by dsimp [vb]; omega, ?_⟩)⟩
          intro hm; unfold isMissingP3Prop at hm; dsimp [va, vb] at hm; omega
        have h2 : G.Adj vb u := by
          refine ⟨by dsimp [vb]; omega, Or.inr (Or.inl ⟨by dsimp [vb]; omega, hu, ?_⟩)⟩
          intro hm; unfold isMissingP3Prop at hm; dsimp [vb] at hm; omega
        exact h1.reachable.trans h2.reachable
    · have h1 : G.Adj va u := by
        refine ⟨by dsimp [va]; omega, Or.inr (Or.inl ⟨le_rfl, hu, ?_⟩)⟩
        intro hm; unfold isMissingP3Prop at hm; dsimp [va] at hm; omega
      exact h1.reachable
  have hto_v0 : ∀ u : Fin (6 * t - 3), G.Reachable v0 u := by
    intro u
    by_cases huL : u.val < a
    · by_cases hu0 : u.val = 0
      · have : u = v0 := Fin.ext hu0; rw [this]
      · exact (show G.Adj v0 u from
          ⟨by dsimp [v0]; omega, Or.inl ⟨by dsimp [v0, a]; omega, huL⟩⟩).reachable
    · exact hbridge.reachable.trans (hto_va u (by omega))
  exact {
    preconnected := fun u v => (hto_v0 u).symm.trans (hto_v0 v)
    nonempty := ⟨v0⟩
  }

/-- `indepNumber (counterexampleGraph t ht) = 3` for all `t ≥ 5`. -/
theorem counterexampleGraph_indepNumber (t : ℕ) (ht : 5 ≤ t) :
    indepNumber (counterexampleGraph t ht) = 3 := by
  classical
  let G := counterexampleGraph t ht
  let a := 3 * t - 3
  apply le_antisymm
  · unfold indepNumber
    apply Finset.sup_le
    intro S hS
    have hind : IsIndepSet G S := (Finset.mem_filter.mp hS).2
    let C1 := S.filter fun u : Fin (6 * t - 3) => u.val < a
    let C2 := S.filter fun u : Fin (6 * t - 3) => a ≤ u.val ∧ (u.val - a) % 3 = 1
    let C3 := S.filter fun u : Fin (6 * t - 3) => a ≤ u.val ∧ (u.val - a) % 3 ≠ 1
    have hsub : S ⊆ C1 ∪ (C2 ∪ C3) := by
      intro u hu
      simp only [C1, C2, C3, Finset.mem_union, Finset.mem_filter]
      by_cases hL : u.val < a
      · left; exact ⟨hu, hL⟩
      · by_cases hr : (u.val - a) % 3 = 1
        · right; left; exact ⟨hu, by omega, hr⟩
        · right; right; exact ⟨hu, by omega, hr⟩
    have hc1 : C1.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
      by_contra hne
      have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
      exact hind u hu'.1 v hv'.1 ⟨Fin.val_ne_of_ne hne, Or.inl ⟨hu'.2, hv'.2⟩⟩
    have hc2 : C2.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
      by_contra hne
      have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
      refine hind u hu'.1 v hv'.1
        ⟨Fin.val_ne_of_ne hne, Or.inr (Or.inl ⟨hu'.2.1, hv'.2.1, ?_⟩)⟩
      intro hm; unfold isMissingP3Prop at hm; omega
    have hc3 : C3.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
      by_contra hne
      have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
      refine hind u hu'.1 v hv'.1
        ⟨Fin.val_ne_of_ne hne, Or.inr (Or.inl ⟨hu'.2.1, hv'.2.1, ?_⟩)⟩
      intro hm; unfold isMissingP3Prop at hm; omega
    calc S.card ≤ (C1 ∪ (C2 ∪ C3)).card := Finset.card_le_card hsub
      _ ≤ C1.card + (C2.card + C3.card) := by grw [Finset.card_union_le, Finset.card_union_le]
      _ ≤ 3 := by omega
  · let w1 : Fin (6 * t - 3) := ⟨1, by omega⟩
    let w2 : Fin (6 * t - 3) := ⟨a + 3, by omega⟩
    let w3 : Fin (6 * t - 3) := ⟨a + 4, by omega⟩
    let I : Finset (Fin (6 * t - 3)) := {w1, w2, w3}
    have hcard : I.card = 3 := by
      have h12 : w1 ≠ w2 := fun h => by
        have := congr_arg Fin.val h; dsimp [w1, w2, a] at this; omega
      have h13 : w1 ≠ w3 := fun h => by
        have := congr_arg Fin.val h; dsimp [w1, w3, a] at this; omega
      have h23 : w2 ≠ w3 := fun h => by
        have := congr_arg Fin.val h; dsimp [w2, w3] at this; omega
      simp [I, h12, h13, h23]
    have hind : IsIndepSet G I := by
      intro u hu v hv hadj
      have hu' : u = w1 ∨ u = w2 ∨ u = w3 := by simpa [I] using hu
      have hv' : v = w1 ∨ v = w2 ∨ v = w3 := by simpa [I] using hv
      change ceAdj t u v at hadj
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
        (unfold ceAdj isMissingP3Prop at hadj; dsimp [w1, w2, w3, a] at hadj; omega)
    unfold indepNumber
    have hle : I.card ≤ (Finset.univ.filter fun S : Finset (Fin (6 * t - 3)) =>
        IsIndepSet G S).sup Finset.card :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hind⟩)
    rw [hcard] at hle; exact hle

/-- Average degree bound: `avgDegree (counterexampleGraph t ht) ≤ 3 * t - 3` for all `t ≥ 5`. -/
theorem counterexampleGraph_avgDegree_le (t : ℕ) (ht : 5 ≤ t) :
    avgDegree (counterexampleGraph t ht) ≤ ((3 * t - 3 : ℕ) : ℝ) := by
  let G := counterexampleGraph t ht
  let a := 3 * t - 3
  let Lset : Finset (Fin (6 * t - 3)) := Finset.univ.filter fun u => u.val < a
  let Rset : Finset (Fin (6 * t - 3)) := Finset.univ.filter fun u => a ≤ u.val
  have hLcard : Lset.card = a := by
    have : Lset = (Finset.range a).attach.image fun x =>
        (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin (6 * t - 3)) := by
      ext v; simp [Lset, Fin.ext_iff]
    rw [this, Finset.card_image_of_injective _ (fun x y h =>
      Subtype.ext (congr_arg Fin.val h)), Finset.card_attach, Finset.card_range]
  have hRcard : Rset.card = 3 * t := by
    have hReq : Rset = Finset.univ.filter fun u : Fin (6 * t - 3) => ¬ u.val < a := by
      ext u; simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have htot : Lset.card + Rset.card = 6 * t - 3 := by
      rw [hReq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_L : ∑ u ∈ Lset, G.degree u = a * (a - 1) + 1 := by
    have hdeg_L : ∀ u ∈ Lset, G.degree u = (a - 1) + if u.val = 0 then 1 else 0 := by
      intro u hu
      have huL : u.val < a := (Finset.mem_filter.mp hu).2
      have hnf : G.neighborFinset u =
          Lset.erase u ∪ (if u.val = 0 then {⟨a, by omega⟩} else ∅) := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase, Lset,
          Finset.mem_filter, Finset.mem_univ, true_and]
        change ceAdj t u v ↔ _
        unfold ceAdj
        constructor
        · intro ⟨hne, h⟩
          rcases h with ⟨_, hvL⟩ | ⟨huR, _, _⟩ | ⟨hu0, hva⟩ | ⟨hua, _⟩
          · left; exact ⟨fun h => hne (congr_arg Fin.val h).symm, hvL⟩
          · omega
          · right; rw [ite_eq_left_iff.mpr (fun h => absurd hu0 h)]
            exact Finset.mem_singleton.mpr (Fin.ext hva)
          · omega
        · intro h
          rcases h with ⟨hne, hvL⟩ | hb
          · exact ⟨fun heq => hne (Fin.ext heq.symm), Or.inl ⟨huL, hvL⟩⟩
          · split_ifs at hb with hu0
            · have hva : v.val = a := congr_arg Fin.val (Finset.mem_singleton.mp hb)
              exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hu0, hva⟩))⟩
            · simp at hb
      have hdisj : Disjoint (Lset.erase u) (if u.val = 0 then {⟨a, by omega⟩} else ∅) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        split_ifs at h2
        · have hvL := (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2
          have hva := congr_arg Fin.val (Finset.mem_singleton.mp h2)
          dsimp at hva; omega
        · simp at h2
      rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj,
        Finset.card_erase_of_mem hu, hLcard]
      split_ifs <;> simp
    calc ∑ u ∈ Lset, G.degree u
        = ∑ u ∈ Lset, ((a - 1) + if u.val = 0 then 1 else 0) := Finset.sum_congr rfl hdeg_L
      _ = Lset.card * (a - 1) + ∑ u ∈ Lset, (if u = ⟨0, by omega⟩ then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          congr 1; apply Finset.sum_congr rfl; intro u _; simp [Fin.ext_iff]
      _ = a * (a - 1) + 1 := by
          rw [hLcard, Finset.sum_ite_eq']
          simp [Lset, show 0 < a by omega]
  have hsum_R : ∑ u ∈ Rset, G.degree u = (3 * t) * (3 * t - 1) - 4 * t + 1 := by
    have hdeg_R : ∀ u ∈ Rset,
        G.degree u + (if (u.val - a) % 3 = 1 then 2 else 1) =
          (3 * t - 1) + if u.val = a then 1 else 0 := by
      intro u hu
      have huR : a ≤ u.val := (Finset.mem_filter.mp hu).2
      let miss : Finset (Fin (6 * t - 3)) :=
        Rset.filter fun v => isMissingP3Prop t u.val v.val
      have hnf : G.neighborFinset u =
          (Rset.erase u \ miss) ∪ (if u.val = a then {⟨0, by omega⟩} else ∅) := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_erase, miss, Rset, Finset.mem_filter, Finset.mem_univ, true_and]
        change ceAdj t u v ↔ _
        unfold ceAdj
        constructor
        · intro ⟨hne, h⟩
          rcases h with ⟨huL, _⟩ | ⟨_, hvR, hnm⟩ | ⟨hu0, _⟩ | ⟨hua, hv0⟩
          · omega
          · left; exact ⟨⟨fun heq => hne (congr_arg Fin.val heq).symm, hvR⟩,
              fun ⟨_, hm⟩ => hnm hm⟩
          · omega
          · right; rw [ite_eq_left_iff.mpr (fun h => absurd hua h)]
            exact Finset.mem_singleton.mpr (Fin.ext hv0)
        · intro h
          rcases h with ⟨⟨hne, hvR⟩, hnm⟩ | hb
          · exact ⟨fun heq => hne (Fin.ext heq.symm),
              Or.inr (Or.inl ⟨huR, hvR, fun hm => hnm ⟨hvR, hm⟩⟩)⟩
          · split_ifs at hb with hua
            · have hv0 : v.val = 0 := congr_arg Fin.val (Finset.mem_singleton.mp hb)
              exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨hua, hv0⟩))⟩
            · simp at hb
      have hmiss_sub : miss ⊆ Rset.erase u := by
        intro v hv
        simp only [miss, Finset.mem_filter] at hv
        refine Finset.mem_erase.mpr ⟨fun h => ?_, hv.1⟩
        rw [h] at hv; unfold isMissingP3Prop at hv; omega
      have hdisj : Disjoint (Rset.erase u \ miss)
          (if u.val = a then {⟨0, by omega⟩} else ∅) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        split_ifs at h2
        · have hvR := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp h1).1).2).2
          have hv0 := congr_arg Fin.val (Finset.mem_singleton.mp h2)
          dsimp at hv0; omega
        · simp at h2
      let q := (u.val - a) / 3
      let p0 : Fin (6 * t - 3) := ⟨a + 3 * q, by omega⟩
      let p1 : Fin (6 * t - 3) := ⟨a + 3 * q + 1, by omega⟩
      let p2 : Fin (6 * t - 3) := ⟨a + 3 * q + 2, by omega⟩
      have hmiss_card : miss.card = if (u.val - a) % 3 = 1 then 2 else 1 := by
        by_cases hr : (u.val - a) % 3 = 1
        · have heq : miss = {p0, p2} := by
            ext v
            simp only [miss, Rset, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            unfold isMissingP3Prop
            constructor
            · intro ⟨hvR, hm⟩; dsimp [p0, p2, q, a] at hm ⊢; omega
            · intro h
              rcases h with h0 | h2
              · dsimp [p0, q, a] at h0
                rw [h0]
                have hsub : 3 * t - 3 + 3 * ((u.val - (3 * t - 3)) / 3) - (3 * t - 3) =
                    3 * ((u.val - (3 * t - 3)) / 3) := by omega
                have hdiv : (3 * t - 3 + 3 * ((u.val - (3 * t - 3)) / 3) - (3 * t - 3)) / 3 =
                    (u.val - (3 * t - 3)) / 3 := by rw [hsub]; omega
                exact ⟨by omega, by omega, by omega, hdiv.symm, Or.inr (by omega)⟩
              · dsimp [p2, q, a] at h2
                rw [h2]
                have hsub : 3 * t - 3 + 3 * ((u.val - (3 * t - 3)) / 3) + 2 - (3 * t - 3) =
                    3 * ((u.val - (3 * t - 3)) / 3) + 2 := by omega
                have hdiv : (3 * t - 3 + 3 * ((u.val - (3 * t - 3)) / 3) + 2 - (3 * t - 3)) / 3 =
                    (u.val - (3 * t - 3)) / 3 := by rw [hsub]; omega
                exact ⟨by omega, by omega, by omega, hdiv.symm, Or.inl (by omega)⟩
          have h02 : p0 ≠ p2 := fun h => by
            have := congr_arg Fin.val h; dsimp [p0, p2] at this; omega
          rw [heq, Finset.card_pair h02, ite_eq_left_iff.mpr (fun hn => absurd hr hn)]
        · have heq : miss = {p1} := by
            ext v
            simp only [miss, Rset, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff]
            unfold isMissingP3Prop
            constructor
            · intro ⟨hvR, hm⟩; dsimp [p1, q, a] at hm ⊢; omega
            · intro hv; dsimp [p1, q, a] at hv
              exact ⟨by omega, by omega, by omega, by omega⟩
          rw [heq, Finset.card_singleton, ite_eq_right_iff.mpr (fun h => absurd h hr)]
      rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj,
        Finset.card_sdiff_of_subset hmiss_sub, Finset.card_erase_of_mem hu, hRcard, hmiss_card]
      by_cases h1 : (u.val - a) % 3 = 1 <;> by_cases h2 : u.val = a <;>
        simp [h1, h2] <;> omega
    have hmid_card : (Rset.filter fun u => (u.val - a) % 3 = 1).card = t := by
      have : (Rset.filter fun u => (u.val - a) % 3 = 1) =
          (Finset.range t).attach.image fun q =>
            (⟨a + 3 * q.1 + 1, by have := Finset.mem_range.mp q.2; omega⟩ :
              Fin (6 * t - 3)) := by
        ext v; simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨(v.val - a) / 3, by omega, by omega⟩
        · intro ⟨q, hq, hv⟩; rw [← hv]; exact ⟨by omega, by omega⟩
      rw [this, Finset.card_image_of_injective _ (fun x y h =>
        Subtype.ext (by have := congr_arg Fin.val h; dsimp at this; omega)),
        Finset.card_attach, Finset.card_range]
    have hmiss_sum : ∑ u ∈ Rset, (if (u.val - a) % 3 = 1 then 2 else 1) = 4 * t := by
      have hpt : ∀ u ∈ Rset, (if (u.val - a) % 3 = 1 then 2 else 1) =
          1 + (if (u.val - a) % 3 = 1 then 1 else 0) := fun u _ => by split_ifs <;> omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        hRcard, Finset.sum_boole, Nat.cast_id]
      omega
    have hbridge_sum : ∑ u ∈ Rset, (if u.val = a then 1 else 0) = 1 := by
      have : ∑ u ∈ Rset, (if u.val = a then 1 else 0) =
          ∑ u ∈ Rset, (if u = ⟨a, by omega⟩ then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => by simp [Fin.ext_iff]
      rw [this, Finset.sum_ite_eq']; simp [Rset]
    have htot := Finset.sum_congr (rfl : Rset = Rset) hdeg_R
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmiss_sum, Finset.sum_const,
      smul_eq_mul, hRcard, hbridge_sum] at htot
    have hge1 : 4 * t ≤ 3 * t * (3 * t - 1) := by
      have : 3 ≤ 3 * t - 1 := by omega
      nlinarith
    omega
  have hsum_deg : ∑ u : Fin (6 * t - 3), G.degree u = 18 * t ^ 2 - 28 * t + 14 := by
    have hReq : Rset = Finset.univ.filter fun u : Fin (6 * t - 3) => ¬ u.val < a := by
      ext u; simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : Fin (6 * t - 3) => u.val < a) (fun u => G.degree u)).symm
    change ∑ u : Fin (6 * t - 3), G.degree u =
      (∑ u ∈ Lset, G.degree u) +
      ∑ u ∈ Finset.univ.filter (fun u : Fin (6 * t - 3) => ¬ u.val < a), G.degree u at hpart
    rw [← hReq] at hpart
    rw [hpart, hsum_L, hsum_R]
    have hsq : a * (a - 1) = 9 * t ^ 2 - 21 * t + 12 := by
      dsimp [a]
      zify [show 3 ≤ 3 * t by omega, show 1 ≤ 3 * t - 3 by omega,
        show 21 * t ≤ 9 * t ^ 2 by nlinarith]
      ring
    have hsq2 : 3 * t * (3 * t - 1) = 9 * t ^ 2 - 3 * t := by
      have hpos_m : 1 ≤ 3 * t := by omega
      have hpos_m2 : 3 * t ≤ 9 * t ^ 2 := by nlinarith
      zify [hpos_m, hpos_m2]
      ring
    have hsub1 : 4 * t ≤ 9 * t ^ 2 - 3 * t := by
      rw [← hsq2]
      have h3m : 3 ≤ 3 * t - 1 := by omega
      nlinarith
    have hsub2 : 28 * t ≤ 18 * t ^ 2 := by nlinarith
    have hsub3 : 21 * t ≤ 9 * t ^ 2 := by nlinarith
    have hsub4 : 3 * t ≤ 9 * t ^ 2 := by nlinarith
    rw [hsq, hsq2]
    omega
  unfold avgDegree
  have hcast : (∑ u : Fin (6 * t - 3), (G.degree u : ℝ)) =
      ((18 * t ^ 2 - 28 * t + 14 : ℕ) : ℝ) := by norm_cast
  rw [hcast]
  have hn_pos : (0 : ℝ) < ((6 * t - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hn_pos]
  have htR : (5 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have h1 : ((18 * t ^ 2 - 28 * t + 14 : ℕ) : ℝ) =
      18 * (t : ℝ) ^ 2 - 28 * (t : ℝ) + 14 := by
    have : 28 * t ≤ 18 * t ^ 2 := by nlinarith
    rw [Nat.cast_add, Nat.cast_sub this]; push_cast; ring
  have h2 : ((3 * t - 3 : ℕ) : ℝ) = 3 * (t : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 3 * t)]; push_cast; ring
  have h3 : ((6 * t - 3 : ℕ) : ℝ) = 6 * (t : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 6 * t)]; push_cast; ring
  rw [h1, h2, h3]; nlinarith

/-- Quadratic form lower bound on the codimension-2 subspace `{x | ∑_L x = 0 ∧ ∑_R x = 0}`. -/
theorem counterexampleGraph_quadForm_ge (t : ℕ) (ht : 5 ≤ t) (x : Fin (6 * t - 3) → ℝ)
    (hL0 : ∑ u ∈ Finset.univ.filter (fun u : Fin (6 * t - 3) => u.val < 3 * t - 3), x u = 0)
    (hR0 : ∑ u ∈ Finset.univ.filter (fun u : Fin (6 * t - 3) => 3 * t - 3 ≤ u.val), x u = 0) :
    ((3 * t - 3 : ℕ) : ℝ) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ ((counterexampleGraph t ht).lapMatrix ℝ *ᵥ x) := by
  classical
  let G := counterexampleGraph t ht
  let a := 3 * t - 3
  let Lset : Finset (Fin (6 * t - 3)) := Finset.univ.filter fun u => u.val < a
  let Rset : Finset (Fin (6 * t - 3)) := Finset.univ.filter fun u => a ≤ u.val
  have hq := G.lapMatrix_toLinearMap₂' ℝ x
  rw [Matrix.toLinearMap₂'_apply'] at hq
  have hdisjLR : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2; omega
  have hunionLR : Lset ∪ Rset = Finset.univ := by
    ext u; simp only [Lset, Rset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have hsplit :
      (∑ u ∈ Lset, ∑ v ∈ Lset, (x u - x v) ^ 2) +
      (∑ u ∈ Rset, ∑ v ∈ Rset, if ¬isMissingP3Prop t u.val v.val
        then (x u - x v) ^ 2 else 0) ≤
      ∑ u : Fin (6 * t - 3), ∑ v : Fin (6 * t - 3),
        if G.Adj u v then (x u - x v) ^ 2 else 0 := by
    have htot_split :
        ∑ u : Fin (6 * t - 3), ∑ v : Fin (6 * t - 3),
          (if G.Adj u v then (x u - x v) ^ 2 else 0) =
        (∑ u ∈ Lset, ∑ v : Fin (6 * t - 3), if G.Adj u v then (x u - x v) ^ 2 else 0) +
        (∑ u ∈ Rset, ∑ v : Fin (6 * t - 3), if G.Adj u v then (x u - x v) ^ 2 else 0) := by
      rw [← Finset.sum_union hdisjLR, hunionLR]
    rw [htot_split]
    have h1 : ∑ u ∈ Lset, ∑ v ∈ Lset, (x u - x v) ^ 2 ≤
        ∑ u ∈ Lset, ∑ v : Fin (6 * t - 3), if G.Adj u v then (x u - x v) ^ 2 else 0 := by
      apply Finset.sum_le_sum; intro u hu
      calc ∑ v ∈ Lset, (x u - x v) ^ 2
          = ∑ v ∈ Lset, (if G.Adj u v then (x u - x v) ^ 2 else 0) := by
            apply Finset.sum_congr rfl; intro v hv
            by_cases huv : u = v
            · subst huv; simp
            · have hadj : G.Adj u v := ⟨Fin.val_ne_of_ne huv,
                Or.inl ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩⟩
              simp [hadj]
        _ ≤ ∑ v : Fin (6 * t - 3), (if G.Adj u v then (x u - x v) ^ 2 else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Lset)
              fun _ _ _ => by split_ifs <;> positivity
    have h2 : ∑ u ∈ Rset, ∑ v ∈ Rset,
          (if ¬isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0) ≤
        ∑ u ∈ Rset, ∑ v : Fin (6 * t - 3), if G.Adj u v then (x u - x v) ^ 2 else 0 := by
      apply Finset.sum_le_sum; intro u hu
      calc ∑ v ∈ Rset, (if ¬isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0)
          = ∑ v ∈ Rset, (if G.Adj u v then (x u - x v) ^ 2 else 0) := by
            apply Finset.sum_congr rfl; intro v hv
            by_cases huv : u = v
            · subst huv; simp
            · have huR := (Finset.mem_filter.mp hu).2
              have hvR := (Finset.mem_filter.mp hv).2
              have hAdjEq : G.Adj u v ↔ ¬isMissingP3Prop t u.val v.val := by
                change ceAdj t u v ↔ _; unfold ceAdj
                constructor
                · intro ⟨_, h⟩
                  rcases h with ⟨hL, _⟩ | ⟨_, _, hnm⟩ | ⟨h0, _⟩ | ⟨_, h0⟩
                  · omega
                  · exact hnm
                  · omega
                  · omega
                · intro hnm
                  exact ⟨Fin.val_ne_of_ne huv, Or.inr (Or.inl ⟨huR, hvR, hnm⟩)⟩
              simp [hAdjEq]
        _ ≤ ∑ v : Fin (6 * t - 3), (if G.Adj u v then (x u - x v) ^ 2 else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Rset)
              fun _ _ _ => by split_ifs <;> positivity
    exact add_le_add h1 h2
  have hcomplete_sum : ∀ (S : Finset (Fin (6 * t - 3))), ∑ u ∈ S, x u = 0 →
      ∑ u ∈ S, ∑ v ∈ S, (x u - x v) ^ 2 = 2 * (S.card : ℝ) * ∑ u ∈ S, x u ^ 2 := by
    intro S hS0
    have hstep : ∀ u ∈ S, ∑ v ∈ S, (x u - x v) ^ 2 =
        (S.card : ℝ) * x u ^ 2 + ∑ v ∈ S, x v ^ 2 := by
      intro u _
      have hexp : ∀ v : Fin (6 * t - 3), (x u - x v) ^ 2 =
          x u ^ 2 - 2 * x u * x v + x v ^ 2 := fun v => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS0,
        mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hLcard : Lset.card = a := by
    have : Lset = (Finset.range a).attach.image fun q =>
        (⟨q.1, by have := Finset.mem_range.mp q.2; omega⟩ : Fin (6 * t - 3)) := by
      ext v; simp [Lset, Fin.ext_iff]
    rw [this, Finset.card_image_of_injective _ (fun x y h =>
      Subtype.ext (congr_arg Fin.val h)), Finset.card_attach, Finset.card_range]
  have hRcard : Rset.card = 3 * t := by
    have hReq : Rset = Finset.univ.filter fun u : Fin (6 * t - 3) => ¬ u.val < a := by
      ext u; simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have htot : Lset.card + Rset.card = 6 * t - 3 := by
      rw [hReq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have hR_eq_clean : ∀ u : Fin (6 * t - 3), u ∈ Rset ↔
      ∃ q < t, u.val = a + 3 * q ∨ u.val = a + 3 * q + 1 ∨ u.val = a + 3 * q + 2 := by
    intro u; simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu; exact ⟨(u.val - a) / 3, by omega, by omega⟩
    · intro ⟨q, _, h⟩; rcases h with h | h | h <;> omega
  have hmiss_ub :
      ∑ u ∈ Rset, ∑ v ∈ Rset,
        (if isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0) ≤
      6 * ∑ u ∈ Rset, x u ^ 2 := by
    let tripleOf : ℕ → Finset (Fin (6 * t - 3)) := fun q =>
      if hq : q < t then
        {⟨a + 3 * q, by omega⟩, ⟨a + 3 * q + 1, by omega⟩, ⟨a + 3 * q + 2, by omega⟩}
      else ∅
    have htriple_eq : ∀ q (hq : q < t), tripleOf q =
        {⟨a + 3 * q, by omega⟩, ⟨a + 3 * q + 1, by omega⟩,
          ⟨a + 3 * q + 2, by omega⟩} := by
      intro q hq
      change (if h : q < t then _ else ∅) = _
      simp [hq]
    have hR_eq : Rset = (Finset.range t).biUnion tripleOf := by
      ext u
      rw [hR_eq_clean, Finset.mem_biUnion]
      constructor
      · intro ⟨q, hq, hu⟩
        refine ⟨q, Finset.mem_range.mpr hq, ?_⟩
        rw [htriple_eq q hq]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact hu
      · intro ⟨q, hqr, hu⟩
        have hq : q < t := Finset.mem_range.mp hqr
        rw [htriple_eq q hq] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu
        exact ⟨q, hq, hu⟩
    have hpair_disj : Set.PairwiseDisjoint (Finset.range t : Set ℕ) tripleOf := by
      intro q1 hq1 q2 hq2 hne
      have h1lt : q1 < t := Finset.mem_range.mp hq1
      have h2lt : q2 < t := Finset.mem_range.mp hq2
      change Disjoint (tripleOf q1) (tripleOf q2)
      rw [htriple_eq q1 h1lt, htriple_eq q2 h2lt, Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu1 hu2; omega
    have htriple : ∀ q ∈ Finset.range t,
        ∑ u ∈ tripleOf q,
          ∑ v ∈ Rset, (if isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0) ≤
        6 * ∑ u ∈ tripleOf q, x u ^ 2 := by
      intro q hqr
      have hq : q < t := Finset.mem_range.mp hqr
      rw [htriple_eq q hq]
      let p0 : Fin (6 * t - 3) := ⟨a + 3 * q, by omega⟩
      let p1 : Fin (6 * t - 3) := ⟨a + 3 * q + 1, by omega⟩
      let p2 : Fin (6 * t - 3) := ⟨a + 3 * q + 2, by omega⟩
      have h01 : p0 ≠ p1 := fun h => by
        have := congr_arg Fin.val h; dsimp [p0, p1] at this; omega
      have h02 : p0 ≠ p2 := fun h => by
        have := congr_arg Fin.val h; dsimp [p0, p2] at this; omega
      have h12 : p1 ≠ p2 := fun h => by
        have := congr_arg Fin.val h; dsimp [p1, p2] at this; omega
      have hsub_T : ({p0, p1, p2} : Finset (Fin (6 * t - 3))) ⊆ Rset := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p0, p1, p2] at hu
        exact (hR_eq_clean u).mpr ⟨q, hq, hu⟩
      have hev_p : ∀ u ∈ ({p0, p1, p2} : Finset (Fin (6 * t - 3))),
          ∑ v ∈ Rset, (if isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0) =
          ∑ v ∈ ({p0, p1, p2} : Finset (Fin (6 * t - 3))),
            (if isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0) := by
        intro u hu
        symm
        apply Finset.sum_subset hsub_T
        intro v _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p0, p1, p2] at hu hnot
        have hnm : ¬isMissingP3Prop t u.val v.val := by
          intro hm; unfold isMissingP3Prop at hm; dsimp [a] at hm; omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnm)]
      have hrhs : 6 * ∑ u ∈ ({p0, p1, p2} : Finset (Fin (6 * t - 3))), x u ^ 2 =
          6 * (x p0 ^ 2 + x p1 ^ 2 + x p2 ^ 2) := by
        simp [Finset.sum_insert, h01, h02, h12]; ring
      rw [Finset.sum_congr rfl hev_p, hrhs]
      simp only [Finset.sum_insert (show p0 ∉ ({p1, p2} : Finset _) by simp [h01, h02]),
        Finset.sum_insert (show p1 ∉ ({p2} : Finset _) by simp [h12]), Finset.sum_singleton]
      have hm00 : ¬isMissingP3Prop t p0.val p0.val := by
        intro hm; unfold isMissingP3Prop at hm; dsimp [p0, a] at hm; omega
      have hm01 : isMissingP3Prop t p0.val p1.val := by
        unfold isMissingP3Prop; dsimp [p0, p1, a]
        exact ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
      have hm02 : ¬isMissingP3Prop t p0.val p2.val := by
        intro hm; unfold isMissingP3Prop at hm; dsimp [p0, p2, a] at hm; omega
      have hm10 : isMissingP3Prop t p1.val p0.val := by
        unfold isMissingP3Prop; dsimp [p0, p1, a]
        exact ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
      have hm11 : ¬isMissingP3Prop t p1.val p1.val := by
        intro hm; unfold isMissingP3Prop at hm; dsimp [p1, a] at hm; omega
      have hm12 : isMissingP3Prop t p1.val p2.val := by
        unfold isMissingP3Prop; dsimp [p1, p2, a]
        exact ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
      have hm20 : ¬isMissingP3Prop t p2.val p0.val := by
        intro hm; unfold isMissingP3Prop at hm; dsimp [p0, p2, a] at hm; omega
      have hm21 : isMissingP3Prop t p2.val p1.val := by
        unfold isMissingP3Prop; dsimp [p1, p2, a]
        exact ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
      have hm22 : ¬isMissingP3Prop t p2.val p2.val := by
        intro hm; unfold isMissingP3Prop at hm; dsimp [p2, a] at hm; omega
      simp only [hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22, ite_true, ite_false]
      nlinarith [sq_nonneg (x p0 + x p1 + x p2), sq_nonneg (x p0 - x p2)]
    let g : Fin (6 * t - 3) → ℝ := fun u =>
      ∑ v ∈ Rset, (if isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0)
    have hsplit_g : ∑ u ∈ Rset, g u = ∑ q ∈ Finset.range t, ∑ u ∈ tripleOf q, g u := by
      have : ∑ u ∈ Rset, g u = ∑ u ∈ (Finset.range t).biUnion tripleOf, g u := by rw [hR_eq]
      rw [this, Finset.sum_biUnion hpair_disj]
    have hsplit_sq : ∑ u ∈ Rset, x u ^ 2 =
        ∑ q ∈ Finset.range t, ∑ u ∈ tripleOf q, x u ^ 2 := by
      have : ∑ u ∈ Rset, x u ^ 2 = ∑ u ∈ (Finset.range t).biUnion tripleOf, x u ^ 2 := by
        rw [hR_eq]
      rw [this, Finset.sum_biUnion hpair_disj]
    calc ∑ u ∈ Rset, g u
        = ∑ q ∈ Finset.range t, ∑ u ∈ tripleOf q, g u := hsplit_g
      _ ≤ ∑ q ∈ Finset.range t, 6 * ∑ u ∈ tripleOf q, x u ^ 2 := Finset.sum_le_sum htriple
      _ = 6 * ∑ u ∈ Rset, x u ^ 2 := by rw [← Finset.mul_sum, ← hsplit_sq]
  have hR_sum_eq :
      ∑ u ∈ Rset, ∑ v ∈ Rset,
        (if ¬isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0) +
      ∑ u ∈ Rset, ∑ v ∈ Rset,
        (if isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0) =
      ∑ u ∈ Rset, ∑ v ∈ Rset, (x u - x v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    by_cases h : isMissingP3Prop t u.val v.val <;> simp [h]
  have hL_eval := hcomplete_sum Lset hL0
  have hR_eval := hcomplete_sum Rset hR0
  have hdot_split : x ⬝ᵥ x = (∑ u ∈ Lset, x u ^ 2) + (∑ u ∈ Rset, x u ^ 2) := by
    unfold dotProduct
    simp_rw [← sq]
    rw [← hunionLR, Finset.sum_union hdisjLR]
  change ((3 * t - 3 : ℕ) : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)
  rw [hq, hdot_split]
  have hLcR : (Lset.card : ℝ) = ((3 * t - 3 : ℕ) : ℝ) := by rw [hLcard]
  have hRcR : (Rset.card : ℝ) = 3 * (t : ℝ) := by rw [hRcard]; push_cast; ring
  have haR : ((3 * t - 3 : ℕ) : ℝ) = 3 * (t : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 3 * t)]; push_cast; ring
  rw [hLcR] at hL_eval
  rw [hRcR] at hR_eval
  have hsumL_nn : 0 ≤ ∑ u ∈ Lset, x u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsumR_nn : 0 ≤ ∑ u ∈ Rset, x u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsumR_lb : 2 * ((3 * t - 3 : ℕ) : ℝ) * ∑ u ∈ Rset, x u ^ 2 ≤
      ∑ u ∈ Rset, ∑ v ∈ Rset,
        (if ¬isMissingP3Prop t u.val v.val then (x u - x v) ^ 2 else 0) := by
    rw [haR]; linarith
  have htot_lb : 2 * ((3 * t - 3 : ℕ) : ℝ) *
      ((∑ u ∈ Lset, x u ^ 2) + ∑ u ∈ Rset, x u ^ 2) ≤
      ∑ u : Fin (6 * t - 3), ∑ v : Fin (6 * t - 3),
        if G.Adj u v then (x u - x v) ^ 2 else 0 := by
    linarith
  linarith

/-- **Main Disproof Theorem (Infinite Family)**:
    For every integer `t ≥ 5`, the connected simple graph `G_t = K_{3t-3} — (K_{3t} - t·P_3)`
    on `n = 6t - 3` vertices has independence number `3` and strictly violates Cazenave's
    Laplacian energy conjecture: `LE(G_t) < 2 * (n - α(G_t))`. -/
theorem cazenave_n2b_disproved (t : ℕ) (ht : 5 ≤ t) :
    let G := counterexampleGraph t ht
    G.Connected ∧ indepNumber G = 3 ∧
      laplacianEnergy G < 2 * (((6 * t - 3 : ℕ) : ℝ) - (indepNumber G : ℝ)) := by
  let G := counterexampleGraph t ht
  have hconn := counterexampleGraph_connected t ht
  have halpha := counterexampleGraph_indepNumber t ht
  have havg := counterexampleGraph_avgDegree_le t ht
  let f1 : (Fin (6 * t - 3) → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun x =>
      ∑ u ∈ Finset.univ.filter (fun u : Fin (6 * t - 3) => u.val < 3 * t - 3), x u
    map_add' := fun x y => by simp [Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [Finset.mul_sum]
  }
  let f2 : (Fin (6 * t - 3) → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun x =>
      ∑ u ∈ Finset.univ.filter (fun u : Fin (6 * t - 3) => 3 * t - 3 ≤ u.val), x u
    map_add' := fun x y => by simp [Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [Finset.mul_sum]
  }
  have hlt := laplacianEnergy_lt_four_mul_avgDegree (by omega) G hconn f1 f2 fun x h1 h2 => by
    have hq := counterexampleGraph_quadForm_ge t ht x h1 h2
    have hnonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun u _ => mul_self_nonneg (x u)
    have hmul : avgDegree G * (x ⬝ᵥ x) ≤ ((3 * t - 3 : ℕ) : ℝ) * (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_right havg hnonneg
    exact le_trans hmul hq
  refine ⟨hconn, halpha, ?_⟩
  rw [halpha]
  have hn_cast : ((6 * t - 3 : ℕ) : ℝ) = 6 * (t : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 6 * t)]; push_cast; ring
  have ha_cast : ((3 * t - 3 : ℕ) : ℝ) = 3 * (t : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 3 * t)]; push_cast; ring
  push_cast at hlt ⊢
  linarith

/-- Concrete minimal instance at `t = 5` (`n = 27`, `m = 162`, `d̄ = 12`, `α = 3`). -/
theorem cazenave_n2b_counterexample_n27 :
    let G := counterexampleGraph 5 (by decide)
    G.Connected ∧ indepNumber G = 3 ∧
      laplacianEnergy G < 2 * ((27 : ℝ) - (indepNumber G : ℝ)) := by
  simpa using cazenave_n2b_disproved 5 (by decide)

end CounterexampleFamily

end RouteC

end
