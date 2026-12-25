/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import LaplacianEnergyUnbounded
import Mathlib.Tactic

/-!
# Signless Laplacian Energy–Independence Number Inequality Disproved at `n = 19`

This module disproves the signless Laplacian analogue of Cazenave's conjecture,
$$\operatorname{LE}^+(G) = \sum_{i=1}^n |q_i(Q(G)) - \bar{d}(G)| \ge 2(n - \alpha(G)),$$
using the remarkably symmetric connected graph on **`n = 19`** vertices:

$$G = K_9 \text{---} (K_{10} - P),$$

where `P` is the Petersen graph and `---` denotes a single bridge edge `(0, 9)`.

Proof outline (zero floating-point arithmetic, zero `native_decide`, standard axioms only):
1. `petersenBarbell` is connected and simple on `19` vertices with `67` edges
   (`avgDegree = 134 / 19`).
2. `indepNumber petersenBarbell = 3` (Petersen is triangle-free, so `α(K_10 - P) = 2`,
   and `α(K_9) = 1`; witness `{1, 9, 10}`).
3. Exact integer identity on the Petersen adjacency matrix `A_P` (verified by `decide`):
   `M2^2 = 6 * (4 * I + 2 * A_P - J)` where `M2 = 2 * A_P + 4 * I - J`.
4. This gives the exact rank-3 PSD quadratic upper bound for every `x : Fin 19 → ℝ`:
   `xᵀ Q x ≤ 7 ‖x‖² + (1_L · x)² + (1/2) (1_R · x)² + ((e_0 + e_9) · x)²`.
5. Applying Bessel's inequality to the orthonormal eigenbasis of `Q` on
   `S = {i | q_i > 134/19}` yields `∑_{i ∈ S} q_i ≤ 7 |S| + 16`, hence
   `LE^+(G) = 2 ∑_{i ∈ S} (q_i - 134/19) ≤ 32 - 2 |S| / 19 ≤ 32 - 2 / 19 < 32`.
-/

public section

namespace SignlessLaplacianEnergyN19

open SimpleGraph Matrix Finset LaplacianEnergyUnbounded

/-- Signless Laplacian matrix `Q(G) = D(G) + A(G)` over `ℝ`. -/
noncomputable def signlessLapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  G.degMatrix ℝ + G.adjMatrix ℝ

/-- `signlessLapMatrix G` is symmetric (hence Hermitian over `ℝ`). -/
theorem isHermitian_signlessLapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (signlessLapMatrix G).IsHermitian := by
  unfold signlessLapMatrix
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add]
  have hd : (G.degMatrix ℝ)ᴴ = G.degMatrix ℝ := by
    ext i j; by_cases h : i = j <;> simp [SimpleGraph.degMatrix, h, eq_comm]
  have ha : (G.adjMatrix ℝ)ᴴ = G.adjMatrix ℝ := by
    ext i j; simp [SimpleGraph.adjMatrix, G.adj_comm]
  rw [hd, ha]

/-- Signless Laplacian energy `LE^+(G) = ∑ i, |q_i(Q(G)) - d̄(G)|`. -/
noncomputable def signlessLaplacianEnergy {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  let hH := isHermitian_signlessLapMatrix G
  ∑ i : Fin n, |hH.eigenvalues i - avgDegree G|

/-- Adjacency predicate for the Petersen graph on `Fin 10`:
    outer 5-cycle `0-1-2-3-4-0`, inner star `5-7-9-6-8-5`, spokes `i-(i+5)`. -/
def petAdj (i j : Fin 10) : Bool :=
  let a := i.val
  let b := j.val
  if a < 5 && b < 5 then ((a + 1) % 5 == b) || ((b + 1) % 5 == a)
  else if 5 ≤ a && 5 ≤ b then
    let x := a - 5; let y := b - 5
    ((x + 2) % 5 == y) || ((y + 2) % 5 == x)
  else (a + 5 == b) || (b + 5 == a)

/-- Adjacency predicate for `K_9 — (K_10 - Petersen)` on `Fin 19`. -/
def pbAdjBool (u v : Fin 19) : Bool :=
  let a := u.val
  let b := v.val
  if a == b then false
  else if a < 9 && b < 9 then true
  else if 9 ≤ a && 9 ≤ b then !petAdj ⟨a - 9, by omega⟩ ⟨b - 9, by omega⟩
  else (a == 0 && b == 9) || (a == 9 && b == 0)

/-- The `n = 19` signless Laplacian counterexample graph `K_9 — (K_10 - Petersen)`. -/
def petersenBarbell : SimpleGraph (Fin 19) where
  Adj u v := pbAdjBool u v = true
  symm := ⟨fun u v h => by
    have hsym : ∀ a b : Fin 19, pbAdjBool a b = pbAdjBool b a := by decide
    rw [hsym]; exact h⟩
  loopless := ⟨fun u h => by
    have hirr : ∀ a : Fin 19, pbAdjBool a a = false := by decide
    rw [hirr] at h; cases h⟩

instance decRel_petersenBarbell : DecidableRel petersenBarbell.Adj :=
  fun u v => inferInstanceAs (Decidable (pbAdjBool u v = true))

/-- `petersenBarbell` is connected. -/
private lemma petersenBarbell_step10 : ∀ v : Fin 19, 9 ≤ v.val →
    petersenBarbell.Adj ⟨9, by omega⟩ v ∨
    ∃ w : Fin 19, petersenBarbell.Adj ⟨9, by omega⟩ w ∧ petersenBarbell.Adj w v := by
  decide

theorem petersenBarbell_connected : petersenBarbell.Connected := by
  have h09 : petersenBarbell.Adj ⟨0, by omega⟩ ⟨9, by omega⟩ := by decide
  have h10 : ∀ u : Fin 19, 9 ≤ u.val → petersenBarbell.Reachable ⟨9, by omega⟩ u := by
    intro u hu
    rcases petersenBarbell_step10 u hu with h1 | ⟨w, h1, h2⟩
    · exact h1.reachable
    · exact h1.reachable.trans h2.reachable
  have hto0 : ∀ u : Fin 19, petersenBarbell.Reachable ⟨0, by omega⟩ u := by
    intro u
    by_cases hL : u.val < 9
    · by_cases hu0 : u.val = 0
      · have : u = ⟨0, by omega⟩ := Fin.ext hu0; rw [this]
      · exact (show petersenBarbell.Adj ⟨0, by omega⟩ u by
          change pbAdjBool ⟨0, by omega⟩ u = true
          simp [pbAdjBool, hL, show (0 : ℕ) ≠ u.val by omega]).reachable
    · exact h09.reachable.trans (h10 u (by omega))
  exact {
    preconnected := fun u v => (hto0 u).symm.trans (hto0 v)
    nonempty := ⟨⟨0, by omega⟩⟩
  }

/-- `indepNumber petersenBarbell = 3`. -/
theorem petersenBarbell_indepNumber : indepNumber petersenBarbell = 3 := by
  classical
  apply le_antisymm
  · unfold indepNumber
    apply Finset.sup_le
    intro S hS
    have hind : IsIndepSet petersenBarbell S := (Finset.mem_filter.mp hS).2
    let SL := S.filter fun u : Fin 19 => u.val < 9
    let SR := S.filter fun u : Fin 19 => 9 ≤ u.val
    have hpart : S = SL ∪ SR := by
      ext u; simp only [SL, SR, mem_union, mem_filter]
      constructor
      · intro hu; by_cases h : u.val < 9
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, by omega⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hcL : SL.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
      by_contra hne
      have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
      have hadj : petersenBarbell.Adj u v := by
        change pbAdjBool u v = true
        simp [pbAdjBool, Fin.val_ne_of_ne hne, hu'.2, hv'.2]
      exact hind u hu'.1 v hv'.1 hadj
    have htri : ∀ a b c : Fin 10,
        !(petAdj a b && petAdj b c && petAdj a c) = true := by decide
    have hcR : SR.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hgt
      have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
      have hw' := mem_filter.mp hw
      have hp_uv : petAdj ⟨u.val - 9, by omega⟩ ⟨v.val - 9, by omega⟩ = true := by
        by_contra hnp
        have hf : petAdj ⟨u.val - 9, by omega⟩ ⟨v.val - 9, by omega⟩ = false :=
          Bool.eq_false_iff.mpr hnp
        have hadj : petersenBarbell.Adj u v := by
          change pbAdjBool u v = true
          simp [pbAdjBool, Fin.val_ne_of_ne huv, show ¬(u.val < 9) by omega, hu'.2, hv'.2, hf]
        exact hind u hu'.1 v hv'.1 hadj
      have hp_vw : petAdj ⟨v.val - 9, by omega⟩ ⟨w.val - 9, by omega⟩ = true := by
        by_contra hnp
        have hf : petAdj ⟨v.val - 9, by omega⟩ ⟨w.val - 9, by omega⟩ = false :=
          Bool.eq_false_iff.mpr hnp
        have hadj : petersenBarbell.Adj v w := by
          change pbAdjBool v w = true
          simp [pbAdjBool, Fin.val_ne_of_ne hvw, show ¬(v.val < 9) by omega, hv'.2, hw'.2, hf]
        exact hind v hv'.1 w hw'.1 hadj
      have hp_uw : petAdj ⟨u.val - 9, by omega⟩ ⟨w.val - 9, by omega⟩ = true := by
        by_contra hnp
        have hf : petAdj ⟨u.val - 9, by omega⟩ ⟨w.val - 9, by omega⟩ = false :=
          Bool.eq_false_iff.mpr hnp
        have hadj : petersenBarbell.Adj u w := by
          change pbAdjBool u w = true
          simp [pbAdjBool, Fin.val_ne_of_ne huw, show ¬(u.val < 9) by omega, hu'.2, hw'.2, hf]
        exact hind u hu'.1 w hw'.1 hadj
      have ht := htri ⟨u.val - 9, by omega⟩ ⟨v.val - 9, by omega⟩ ⟨w.val - 9, by omega⟩
      simp [hp_uv, hp_vw, hp_uw] at ht
    calc S.card = (SL ∪ SR).card := by rw [hpart]
      _ ≤ SL.card + SR.card := card_union_le _ _
      _ ≤ 3 := by omega
  · let I : Finset (Fin 19) := {⟨1, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩}
    have hcard : I.card = 3 := by decide
    have hind : IsIndepSet petersenBarbell I := fun u hu v hv => by
      have : ∀ a ∈ I, ∀ b ∈ I, pbAdjBool a b = false := by decide
      change ¬(pbAdjBool u v = true)
      rw [this u hu v hv]; decide
    have hmem : I ∈ Finset.univ.powerset.filter (IsIndepSet petersenBarbell) :=
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ I), hind⟩
    calc 3 = I.card := hcard.symm
      _ ≤ indepNumber petersenBarbell := Finset.le_sup (f := Finset.card) hmem

/-- Exact average degree of `petersenBarbell` is `134 / 19`. -/
theorem petersenBarbell_avgDegree : avgDegree petersenBarbell = 134 / 19 := by
  have hsum : ∑ v : Fin 19, petersenBarbell.degree v = 134 := by
    have hdeg : ∀ v : Fin 19, petersenBarbell.degree v =
        (Finset.univ.filter fun w : Fin 19 => pbAdjBool v w = true).card := fun v => by
      rw [← petersenBarbell.card_neighborFinset_eq_degree]
      congr 1; ext w
      rw [SimpleGraph.mem_neighborFinset, mem_filter]
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    simp_rw [hdeg]
    decide
  unfold avgDegree
  have hsumR : ∑ v : Fin 19, (petersenBarbell.degree v : ℝ) = 134 := by exact_mod_cast hsum
  rw [hsumR]; norm_num

/-- Integer matrix `M2 = 2 * A_P + 4 * I - J` on `Fin 10`. -/
def petM2 (i j : Fin 10) : ℤ :=
  2 * (if petAdj i j then 1 else 0) + 4 * (if i = j then 1 else 0) - 1

/-- Exact matrix-square identity for the Petersen graph:
    `M2^2 = 6 * (4 * I + 2 * A_P - J)` (verified purely by `decide`). -/
private lemma petM2_sq_eq (i j : Fin 10) :
    ∑ k : Fin 10, petM2 i k * petM2 k j =
      6 * (4 * (if i = j then (1 : ℤ) else 0) + 2 * (if petAdj i j then 1 else 0) - 1) := by
  revert i j; decide

private lemma petM2_symm (i j : Fin 10) : petM2 i j = petM2 j i := by
  revert i j; decide

private lemma signless_quadForm_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) :
    x ⬝ᵥ (signlessLapMatrix G *ᵥ x) =
      (∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u + x v) ^ 2 else 0)) / 2 := by
  have h1 : x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) = ∑ u : Fin n, (G.degree u : ℝ) * x u ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.degMatrix, Matrix.diagonal_apply]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_eq_single u]
    · simp; ring
    · intro v _ hvu; simp [hvu.symm]
    · intro h; exact absurd (Finset.mem_univ u) h
  have h2 : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u * x v else 0) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
    split_ifs <;> ring
  have hdeg_sum : ∑ u : Fin n, (G.degree u : ℝ) * x u ^ 2 =
      ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u ^ 2 else 0) := by
    apply Finset.sum_congr rfl; intro u _
    have hcard : (G.degree u : ℝ) = ∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0 := by
      rw [← G.card_neighborFinset_eq_degree]
      have hf : G.neighborFinset u = Finset.univ.filter fun v => G.Adj u v := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hf, Finset.sum_boole]
    rw [hcard, Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _
    split_ifs <;> ring
  have hswap : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x v ^ 2 else 0) =
      ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u ^ 2 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
    simp [G.adj_comm]
  have hadd : x ⬝ᵥ (signlessLapMatrix G *ᵥ x) =
      x ⬝ᵥ (G.degMatrix ℝ *ᵥ x) + x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    unfold signlessLapMatrix; rw [Matrix.add_mulVec, dotProduct_add]
  have hsq : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u + x v) ^ 2 else 0) =
      ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u ^ 2 else 0) +
      2 * (∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u * x v else 0)) +
      ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x v ^ 2 else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
    split_ifs <;> ring
  linarith

/-- Rank-3 PSD quadratic upper bound on `Q(petersenBarbell)`:
    `xᵀ Q x ≤ 7 ‖x‖² + (1_L · x)² + (1/2) (1_R · x)² + ((e_0 + e_9) · x)²`. -/
theorem petersenBarbell_quadForm_le (x : Fin 19 → ℝ) :
    let u1 : Fin 19 → ℝ := fun i => if i.val < 9 then 1 else 0
    let u2 : Fin 19 → ℝ := fun i => if 9 ≤ i.val then 1 else 0
    let u3 : Fin 19 → ℝ := fun i => if i.val = 0 ∨ i.val = 9 then 1 else 0
    x ⬝ᵥ (signlessLapMatrix petersenBarbell *ᵥ x) ≤
      7 * (x ⬝ᵥ x) + (u1 ⬝ᵥ x) ^ 2 + (1 / 2 : ℝ) * (u2 ⬝ᵥ x) ^ 2 +
        (u3 ⬝ᵥ x) ^ 2 := by
  intro u1 u2 u3
  rw [signless_quadForm_eq]
  let Lset : Finset (Fin 19) := Finset.univ.filter fun i => i.val < 9
  let Rset : Finset (Fin 19) := Finset.univ.filter fun i => 9 ≤ i.val
  have hdisj : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hunion : (Finset.univ : Finset (Fin 19)) = Lset ∪ Rset := by
    ext i; simp only [Lset, Rset, mem_union, mem_filter, mem_univ, true_and]
    exact ⟨fun _ => by omega, fun _ => trivial⟩
  -- Left block K_9: (1/2) ∑_{L×L, u≠v} (x_u + x_v)^2 = 7 ∑_L x_u^2 + (∑_L x_u)^2
  have hL : (∑ u ∈ Lset, ∑ v ∈ Lset,
      (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0)) / 2 =
      7 * ∑ u ∈ Lset, x u ^ 2 + (∑ u ∈ Lset, x u) ^ 2 := by
    have hpt : ∀ u ∈ Lset, ∀ v ∈ Lset,
        (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) =
        (x u + x v) ^ 2 - if u = v then 4 * x u ^ 2 else 0 := by
      intro u hu v hv
      by_cases huv : u = v
      · subst huv; simp; ring
      · have hadj : petersenBarbell.Adj u v := by
          change pbAdjBool u v = true
          simp [pbAdjBool, Fin.val_ne_of_ne huv, (mem_filter.mp hu).2, (mem_filter.mp hv).2]
        simp [hadj, huv]
    have hcardL : Lset.card = 9 := by
      change (Finset.univ.filter fun i : Fin 19 => i.val < 9).card = 9; decide
    have h1 : ∑ v ∈ Lset, ∑ w ∈ Lset,
        (if petersenBarbell.Adj v w then (x v + x w) ^ 2 else 0) =
        ∑ v ∈ Lset, ∑ w ∈ Lset, (x v + x w) ^ 2 - 4 * ∑ v ∈ Lset, x v ^ 2 := by
      rw [show (4 : ℝ) * ∑ u ∈ Lset, x u ^ 2 =
          ∑ u ∈ Lset, ∑ v ∈ Lset, (if u = v then 4 * x u ^ 2 else 0) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u hu
        simp [hu]]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro u hu
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v hv => hpt u hu v hv
    have h2 : ∑ u ∈ Lset, ∑ v ∈ Lset, (x u + x v) ^ 2 =
        2 * (Lset.card : ℝ) * ∑ u ∈ Lset, x u ^ 2 +
          2 * (∑ u ∈ Lset, x u) ^ 2 := by
      have hs : ∀ u : Fin 19,
          ∑ v ∈ Lset, (x u + x v) ^ 2 =
          (Lset.card : ℝ) * x u ^ 2 + 2 * x u * (∑ v ∈ Lset, x v) +
            ∑ v ∈ Lset, x v ^ 2 := fun u => by
        have hp : ∀ v : Fin 19, (x u + x v) ^ 2 = x u ^ 2 + 2 * x u * x v + x v ^ 2 :=
          fun _ => by ring
        simp_rw [hp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [hs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      rw [show ∑ u ∈ Lset, 2 * x u * ∑ v ∈ Lset, x v =
          2 * (∑ u ∈ Lset, x u) * (∑ v ∈ Lset, x v) by
        rw [Finset.mul_sum]; simp_rw [← Finset.sum_mul, Finset.mul_sum]]
      ring
    rw [h1, h2, hcardL]; push_cast; ring
  -- Cross (bridge) contribution: (x_0 + x_9)^2
  have hcross :
      (∑ u ∈ Lset, ∑ v ∈ Rset, (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) +
       ∑ u ∈ Rset, ∑ v ∈ Lset,
         (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0)) / 2 =
      (x ⟨0, by omega⟩ + x ⟨9, by omega⟩) ^ 2 := by
    have hc1 : ∑ u ∈ Lset, ∑ v ∈ Rset,
        (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) =
        (x ⟨0, by omega⟩ + x ⟨9, by omega⟩) ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [Finset.sum_eq_single ⟨9, by omega⟩]
        · have h09a : petersenBarbell.Adj 0 9 := by
            change pbAdjBool 0 9 = true; decide
          exact ite_eq_left h09a
        · intro v hv hne
          have hna : ¬petersenBarbell.Adj 0 v := by
            change ¬(pbAdjBool 0 v = true)
            have hv9 : 9 ≤ v.val := (mem_filter.mp hv).2
            have hvne : v.val ≠ 9 := fun h => hne (Fin.ext h)
            simp [pbAdjBool, hv9, hvne, show ¬(v.val < 9) by omega,
              show (0 : ℕ) ≠ v.val by omega]
          exact ite_eq_right hna
        · intro h; exact absurd (mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩) h
      · intro u hu hne
        apply Finset.sum_eq_zero; intro v hv
        have hna : ¬petersenBarbell.Adj u v := by
          change ¬(pbAdjBool u v = true)
          have hu9 : u.val < 9 := (mem_filter.mp hu).2
          have hv9 : 9 ≤ v.val := (mem_filter.mp hv).2
          have hune : u.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [pbAdjBool, hu9, hv9, hune, show ¬(9 ≤ u.val) by omega,
            show u.val ≠ 9 by omega, show ¬(v.val < 9) by omega, show u.val ≠ v.val by omega]
        simp [hna]
      · intro h; exact absurd (mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩) h
    have hc2 : ∑ u ∈ Rset, ∑ v ∈ Lset,
        (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) =
        (x ⟨0, by omega⟩ + x ⟨9, by omega⟩) ^ 2 := by
      rw [Finset.sum_comm]
      have : ∀ u ∈ Lset, ∀ v ∈ Rset,
          (if petersenBarbell.Adj v u then (x v + x u) ^ 2 else 0) =
          (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) := fun u _ v _ => by
        simp [petersenBarbell.adj_comm, add_comm]
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => this u hu v hv]
      exact hc1
    rw [hc1, hc2]; ring
  -- Right block K_10 - P contribution via exact identity petM2_sq_eq
  let y : Fin 10 → ℝ := fun i => x ⟨9 + i.val, by omega⟩
  have hR_sum_eq : ∑ u ∈ Rset, x u = ∑ i : Fin 10, y i := by
    refine Finset.sum_bij (fun u hu => ⟨u.val - 9, by
      have := (mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a ha b hb h
      have ha9 := (mem_filter.mp ha).2; have hb9 := (mem_filter.mp hb).2
      exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    · intro i _
      exact ⟨⟨9 + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro u hu
      have hu9 := (mem_filter.mp hu).2
      simp only [y]; congr 1; exact Fin.ext (by dsimp; omega)
  have hR_sq_eq : ∑ u ∈ Rset, x u ^ 2 = ∑ i : Fin 10, y i ^ 2 := by
    refine Finset.sum_bij (fun u hu => ⟨u.val - 9, by
      have := (mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a ha b hb h
      have ha9 := (mem_filter.mp ha).2; have hb9 := (mem_filter.mp hb).2
      exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    · intro i _
      exact ⟨⟨9 + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro u hu
      have hu9 := (mem_filter.mp hu).2
      simp only [y]; congr 2; exact Fin.ext (by dsimp; omega)
  have hR_q_eq : (∑ u ∈ Rset, ∑ v ∈ Rset,
      (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0)) / 2 =
      6 * ∑ i : Fin 10, y i ^ 2 +
      ∑ i : Fin 10, ∑ j : Fin 10,
        (if i ≠ j ∧ !petAdj i j then y i * y j else 0) := by
    have hdbl : ∑ u ∈ Rset, ∑ v ∈ Rset,
        (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) =
        ∑ i : Fin 10, ∑ j : Fin 10,
          (if i ≠ j ∧ !petAdj i j then (y i + y j) ^ 2 else 0) := by
      refine Finset.sum_bij (fun u hu => ⟨u.val - 9, by
        have := (mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro a ha b hb h
        have ha9 := (mem_filter.mp ha).2; have hb9 := (mem_filter.mp hb).2
        exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
      · intro i _
        exact ⟨⟨9 + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro u hu
        refine Finset.sum_bij (fun v hv => ⟨v.val - 9, by
          have := (mem_filter.mp hv).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a ha b hb h
          have ha9 := (mem_filter.mp ha).2; have hb9 := (mem_filter.mp hb).2
          exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
        · intro j _
          exact ⟨⟨9 + j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro v hv
          have hu9 := (mem_filter.mp hu).2; have hv9 := (mem_filter.mp hv).2
          have huf : (⟨9 + (u.val - 9), by omega⟩ : Fin 19) = u := Fin.ext (by dsimp; omega)
          have hvf : (⟨9 + (v.val - 9), by omega⟩ : Fin 19) = v := Fin.ext (by dsimp; omega)
          have hadj_iff : petersenBarbell.Adj u v ↔
              (⟨u.val - 9, by omega⟩ : Fin 10) ≠ ⟨v.val - 9, by omega⟩ ∧
              (!petAdj ⟨u.val - 9, by omega⟩ ⟨v.val - 9, by omega⟩) = true := by
            change pbAdjBool u v = true ↔ _
            unfold pbAdjBool
            by_cases heq : u.val = v.val
            · simp [heq]
            · have hne : (⟨u.val - 9, by omega⟩ : Fin 10) ≠ ⟨v.val - 9, by omega⟩ :=
                fun h => heq (by have := congr_arg Fin.val h; dsimp at this; omega)
              cases hp : petAdj ⟨u.val - 9, by omega⟩ ⟨v.val - 9, by omega⟩ <;>
                simp [heq, hu9, hv9, hne, show ¬(u.val < 9) by omega, hp]
          simp only [y, huf, hvf, hadj_iff]
    have hdeg6 : ∀ i : Fin 10,
        ∑ j : Fin 10, (if i ≠ j ∧ !petAdj i j then (1 : ℝ) else 0) = 6 := by
      intro i
      have : ∀ k : Fin 10, (Finset.univ.filter fun j : Fin 10 =>
          k ≠ j ∧ !petAdj k j = true).card = 6 := by decide
      have hcard := this i
      have hcast : ((Finset.univ.filter fun j : Fin 10 =>
          i ≠ j ∧ !petAdj i j = true).card : ℝ) = 6 := by exact_mod_cast hcard
      rw [← hcast, Finset.sum_boole]
      congr 1
    have hsym_pet : ∀ i j : Fin 10, petAdj i j = petAdj j i := by decide
    have hsplit : ∑ i : Fin 10, ∑ j : Fin 10,
        (if i ≠ j ∧ !petAdj i j then (y i + y j) ^ 2 else 0) =
        ∑ i : Fin 10, ∑ j : Fin 10,
          (if i ≠ j ∧ !petAdj i j then y i ^ 2 else 0) +
        2 * ∑ i : Fin 10, ∑ j : Fin 10,
          (if i ≠ j ∧ !petAdj i j then y i * y j else 0) +
        ∑ i : Fin 10, ∑ j : Fin 10,
          (if i ≠ j ∧ !petAdj i j then y j ^ 2 else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    have h1 : ∑ i : Fin 10, ∑ j : Fin 10,
        (if i ≠ j ∧ !petAdj i j then y i ^ 2 else 0) = 6 * ∑ i : Fin 10, y i ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      have := congr_arg (· * y i ^ 2) (hdeg6 i)
      rw [Finset.sum_mul] at this
      calc ∑ j : Fin 10, (if i ≠ j ∧ !petAdj i j then y i ^ 2 else 0)
          = ∑ j : Fin 10, (if i ≠ j ∧ !petAdj i j then (1 : ℝ) else 0) * y i ^ 2 := by
              apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
        _ = 6 * y i ^ 2 := this
    have h2 : ∑ i : Fin 10, ∑ j : Fin 10,
        (if i ≠ j ∧ !petAdj i j then y j ^ 2 else 0) = 6 * ∑ i : Fin 10, y i ^ 2 := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin 10, ∑ i : Fin 10, (if i ≠ j ∧ !petAdj i j then y j ^ 2 else 0)
          = ∑ j : Fin 10, ∑ i : Fin 10, (if j ≠ i ∧ !petAdj j i then y j ^ 2 else 0) := by
              apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _
              simp [ne_comm, hsym_pet i j]
        _ = 6 * ∑ j : Fin 10, y j ^ 2 := h1
    rw [hdbl, hsplit, h1, h2]; ring
  -- SOS identity: 7‖y‖² + (1/2)(∑y)² - Q_R(y) = (1/12) ∑_k (∑_i M2_{ki} y_i)² ≥ 0
  have hR_le : 6 * ∑ i : Fin 10, y i ^ 2 +
      ∑ i : Fin 10, ∑ j : Fin 10, (if i ≠ j ∧ !petAdj i j then y i * y j else 0) ≤
      7 * ∑ i : Fin 10, y i ^ 2 + (1 / 2 : ℝ) * (∑ i : Fin 10, y i) ^ 2 := by
    have hsos_nn : 0 ≤ ∑ k : Fin 10, (∑ i : Fin 10, (petM2 k i : ℝ) * y i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsos_eq : ∑ k : Fin 10, (∑ i : Fin 10, (petM2 k i : ℝ) * y i) ^ 2 =
        12 * (7 * ∑ i : Fin 10, y i ^ 2 + (1 / 2 : ℝ) * (∑ i : Fin 10, y i) ^ 2 -
          (6 * ∑ i : Fin 10, y i ^ 2 +
           ∑ i : Fin 10, ∑ j : Fin 10,
             (if i ≠ j ∧ !petAdj i j then y i * y j else 0))) := by
      have hexp : ∑ k : Fin 10, (∑ i : Fin 10, (petM2 k i : ℝ) * y i) ^ 2 =
          ∑ i : Fin 10, ∑ j : Fin 10,
            (∑ k : Fin 10, (petM2 i k : ℝ) * (petM2 k j : ℝ)) * (y i * y j) := by
        calc ∑ k : Fin 10, (∑ i : Fin 10, (petM2 k i : ℝ) * y i) ^ 2
            = ∑ k : Fin 10, ∑ i : Fin 10, ∑ j : Fin 10,
                ((petM2 i k : ℝ) * (petM2 k j : ℝ)) * (y i * y j) := by
              apply Finset.sum_congr rfl; intro k _
              rw [sq, Finset.sum_mul_sum]
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
              rw [petM2_symm k i]; ring
          _ = ∑ i : Fin 10, ∑ j : Fin 10,
                ∑ k : Fin 10, ((petM2 i k : ℝ) * (petM2 k j : ℝ)) * (y i * y j) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_comm]
          _ = ∑ i : Fin 10, ∑ j : Fin 10,
                (∑ k : Fin 10, (petM2 i k : ℝ) * (petM2 k j : ℝ)) * (y i * y j) := by
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
              rw [Finset.sum_mul]
      rw [hexp]
      have hsqR : ∀ i j : Fin 10,
          ∑ k : Fin 10, (petM2 i k : ℝ) * (petM2 k j : ℝ) =
          6 * (4 * (if i = j then (1 : ℝ) else 0) +
               2 * (if petAdj i j then (1 : ℝ) else 0) - 1) := by
        intro i j
        have := congr_arg (Int.cast (R := ℝ)) (petM2_sq_eq i j)
        push_cast at this
        simpa [apply_ite (Int.cast (R := ℝ))] using this
      simp_rw [hsqR]
      have hsum_ij : ∑ i : Fin 10, ∑ j : Fin 10,
          (6 * (4 * (if i = j then (1 : ℝ) else 0) +
                2 * (if petAdj i j then (1 : ℝ) else 0) - 1)) * (y i * y j) =
          12 * ∑ i : Fin 10, y i ^ 2 +
          6 * (∑ i : Fin 10, y i) ^ 2 -
          12 * ∑ i : Fin 10, ∑ j : Fin 10,
            (if i ≠ j ∧ !petAdj i j then y i * y j else 0) := by
        have hpt : ∀ i j : Fin 10,
            (6 * (4 * (if i = j then (1 : ℝ) else 0) +
                  2 * (if petAdj i j then (1 : ℝ) else 0) - 1)) * (y i * y j) =
            (if i = j then 12 * y i ^ 2 else 0) + 6 * (y i * y j) -
            12 * (if i ≠ j ∧ !petAdj i j then y i * y j else 0) := by
          intro i j
          have hno_loop : ∀ a : Fin 10, petAdj a a = false := by decide
          by_cases hij : i = j
          · subst hij; simp [hno_loop i]; ring
          · by_cases hp : petAdj i j = true
            · simp only [hij, hp, ite_true, ite_false, Bool.not_true, Bool.false_eq_true,
                and_false, mul_one, mul_zero, zero_add]
              ring
            · have hf : petAdj i j = false := Bool.eq_false_iff.mpr hp
              simp only [hij, hf, ite_true, ite_false, Bool.not_false, Bool.false_eq_true,
                ne_eq, not_false_eq_true, and_self, mul_zero, add_zero, zero_add]
              ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hdiag : ∑ i : Fin 10, ∑ j : Fin 10, (if i = j then 12 * y i ^ 2 else 0) =
            12 * ∑ i : Fin 10, y i ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp
        rw [hdiag]; simp_rw [← Finset.sum_mul]; ring
      rw [hsum_ij]; ring
    linarith
  -- Combine L, R, cross
  have hfull_split :
      ∑ u : Fin 19, ∑ v : Fin 19, (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) =
      ∑ u ∈ Lset, ∑ v ∈ Lset, (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) +
      ∑ u ∈ Rset, ∑ v ∈ Rset, (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) +
      (∑ u ∈ Lset, ∑ v ∈ Rset, (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) +
       ∑ u ∈ Rset, ∑ v ∈ Lset,
         (if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0)) := by
    rw [hunion, Finset.sum_union hdisj]
    have s1 := Finset.sum_congr (rfl : Lset = Lset) fun u _ =>
      Finset.sum_union (f := fun v => if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) hdisj
    have s2 := Finset.sum_congr (rfl : Rset = Rset) fun u _ =>
      Finset.sum_union (f := fun v => if petersenBarbell.Adj u v then (x u + x v) ^ 2 else 0) hdisj
    rw [s1, s2, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  have hxx : x ⬝ᵥ x = ∑ u ∈ Lset, x u ^ 2 + ∑ u ∈ Rset, x u ^ 2 := by
    unfold dotProduct; rw [hunion, Finset.sum_union hdisj]
    congr 1 <;> (apply Finset.sum_congr rfl; intro u _; ring)
  have hu1 : u1 ⬝ᵥ x = ∑ u ∈ Lset, x u := by
    unfold dotProduct; simp [u1, Lset, Finset.sum_filter]
  have hu2 : u2 ⬝ᵥ x = ∑ u ∈ Rset, x u := by
    unfold dotProduct; simp [u2, Rset, Finset.sum_filter]
  have hu3 : u3 ⬝ᵥ x = x ⟨0, by omega⟩ + x ⟨9, by omega⟩ := by
    unfold dotProduct
    have h09 : (⟨0, by omega⟩ : Fin 19) ≠ ⟨9, by omega⟩ := by decide
    have hfilt : (Finset.univ.filter fun i : Fin 19 => i.val = 0 ∨ i.val = 9) =
        {⟨0, by omega⟩, ⟨9, by omega⟩} := by decide
    calc ∑ i : Fin 19, u3 i * x i
        = ∑ i ∈ Finset.univ.filter (fun i : Fin 19 => i.val = 0 ∨ i.val = 9), x i := by
          simp [u3, Finset.sum_filter]
      _ = x ⟨0, by omega⟩ + x ⟨9, by omega⟩ := by rw [hfilt, Finset.sum_pair h09]
  rw [hfull_split, hxx, hu1, hu2, hu3, hR_sum_eq, hR_sq_eq]
  linarith [hL, hcross, hR_q_eq, hR_le]

private lemma bessel_eigvec_subset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (u : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ i ∈ S, (u ⬝ᵥ (fun k => hA.eigenvectorBasis i k)) ^ 2 ≤ u ⬝ᵥ u := by
  let b := hA.eigenvectorBasis
  let ue : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  have hparseval : ∑ i : Fin n, (@inner ℝ _ _ (b i) ue) ^ 2 = ‖ue‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_inner_right ue
  have hinner : ∀ i : Fin n,
      @inner ℝ _ _ (b i) ue = u ⬝ᵥ (fun k => b i k) := fun i => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, ue]
  have hnorm : ‖ue‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, ue, sq, Real.norm_eq_abs]
  calc ∑ i ∈ S, (u ⬝ᵥ (fun k => b i k)) ^ 2
      = ∑ i ∈ S, (@inner ℝ _ _ (b i) ue) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; rw [hinner i]
    _ ≤ ∑ i : Fin n, (@inner ℝ _ _ (b i) ue) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = u ⬝ᵥ u := by rw [hparseval, hnorm]

/-- **Signless Laplacian Analogue of Cazenave's Conjecture Disproved at `n = 19`**:
    `LE^+(K_9 — (K_10 - Petersen)) ≤ 32 - 2/19 < 32 = 2 * (19 - α)`. -/
theorem signless_cazenave_n2b_disproved_n19 :
    signlessLaplacianEnergy petersenBarbell <
      2 * ((19 : ℝ) - (indepNumber petersenBarbell : ℝ)) := by
  let G := petersenBarbell
  let Q := signlessLapMatrix G
  have hH : Q.IsHermitian := isHermitian_signlessLapMatrix G
  let q : Fin 19 → ℝ := hH.eigenvalues
  let ev : Fin 19 → (Fin 19 → ℝ) := fun i k => hH.eigenvectorBasis i k
  let dbar : ℝ := avgDegree G
  have hdbar : dbar = 134 / 19 := petersenBarbell_avgDegree
  have htrace : ∑ i : Fin 19, q i = 19 * dbar := by
    have ht1 : Q.trace = ∑ i : Fin 19, q i := hH.trace_eq_sum_eigenvalues
    have ht2 : Q.trace = ∑ v : Fin 19, (G.degree v : ℝ) := by
      rw [Matrix.trace]; apply Finset.sum_congr rfl; intro v _
      simp [Q, signlessLapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    dsimp [dbar]; unfold avgDegree; rw [← ht1, ht2]; push_cast; ring
  have hsum_zero : ∑ i : Fin 19, (q i - dbar) = 0 := by
    rw [Finset.sum_sub_distrib, htrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; ring
  let S : Finset (Fin 19) := Finset.univ.filter fun i => dbar < q i
  have hle_eq : signlessLaplacianEnergy G = 2 * ∑ i ∈ S, (q i - dbar) := by
    change ∑ i : Fin 19, |q i - dbar| = 2 * ∑ i ∈ S, (q i - dbar)
    have hsplit : ∑ i ∈ S, (q i - dbar) + ∑ i ∈ Sᶜ, (q i - dbar) = 0 := by
      rw [Finset.sum_add_sum_compl, hsum_zero]
    have habs : ∑ i : Fin 19, |q i - dbar| =
        ∑ i ∈ S, |q i - dbar| + ∑ i ∈ Sᶜ, |q i - dbar| :=
      (Finset.sum_add_sum_compl S _).symm
    have h1 : ∑ i ∈ S, |q i - dbar| = ∑ i ∈ S, (q i - dbar) :=
      Finset.sum_congr rfl fun i hi => abs_of_pos (sub_pos.mpr (mem_filter.mp hi).2)
    have h2 : ∑ i ∈ Sᶜ, |q i - dbar| = ∑ i ∈ Sᶜ, (dbar - q i) := by
      apply Finset.sum_congr rfl; intro i hi
      have hle : q i ≤ dbar := not_lt.mp fun hlt =>
        (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, hlt⟩)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have h3 : ∑ i ∈ Sᶜ, (dbar - q i) = -∑ i ∈ Sᶜ, (q i - dbar) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    linarith
  let u1 : Fin 19 → ℝ := fun i => if i.val < 9 then 1 else 0
  let u2 : Fin 19 → ℝ := fun i => if 9 ≤ i.val then 1 else 0
  let u3 : Fin 19 → ℝ := fun i => if i.val = 0 ∨ i.val = 9 then 1 else 0
  have hu1_sq : u1 ⬝ᵥ u1 = 9 := by
    unfold dotProduct
    have : (Finset.univ.filter fun i : Fin 19 => i.val < 9).card = 9 := by decide
    have h : ∑ i : Fin 19, u1 i * u1 i =
        ((Finset.univ.filter fun i : Fin 19 => i.val < 9).card : ℝ) := by
      rw [← Finset.sum_boole]; apply Finset.sum_congr rfl; intro i _
      dsimp [u1]; split_ifs <;> norm_num
    rw [h, this]; norm_num
  have hu2_sq : u2 ⬝ᵥ u2 = 10 := by
    unfold dotProduct
    have : (Finset.univ.filter fun i : Fin 19 => 9 ≤ i.val).card = 10 := by decide
    have h : ∑ i : Fin 19, u2 i * u2 i =
        ((Finset.univ.filter fun i : Fin 19 => 9 ≤ i.val).card : ℝ) := by
      rw [← Finset.sum_boole]; apply Finset.sum_congr rfl; intro i _
      dsimp [u2]; split_ifs <;> norm_num
    rw [h, this]; norm_num
  have hu3_sq : u3 ⬝ᵥ u3 = 2 := by
    unfold dotProduct
    have : (Finset.univ.filter fun i : Fin 19 => i.val = 0 ∨ i.val = 9).card = 2 := by decide
    have h : ∑ i : Fin 19, u3 i * u3 i =
        ((Finset.univ.filter fun i : Fin 19 => i.val = 0 ∨ i.val = 9).card : ℝ) := by
      rw [← Finset.sum_boole]; apply Finset.sum_congr rfl; intro i _
      dsimp [u3]; split_ifs <;> norm_num
    rw [h, this]; norm_num
  have hS_sum_le : ∑ i ∈ S, q i ≤ 7 * (S.card : ℝ) + 16 := by
    have hpt : ∀ i ∈ S, q i ≤
        7 + (u1 ⬝ᵥ ev i) ^ 2 + (1 / 2 : ℝ) * (u2 ⬝ᵥ ev i) ^ 2 + (u3 ⬝ᵥ ev i) ^ 2 := by
      intro i _
      have hnorm : ev i ⬝ᵥ ev i = 1 := by
        have h := hH.eigenvectorBasis.orthonormal.1 i
        have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [dotProduct, ev, sq, Real.norm_eq_abs, sq_abs] using hsq
      have heig : ev i ⬝ᵥ (Q *ᵥ ev i) = q i := by
        rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
      have hqb := petersenBarbell_quadForm_le (ev i)
      dsimp only at hqb
      rw [heig, hnorm, mul_one] at hqb
      exact hqb
    have hb1 : ∑ i ∈ S, (u1 ⬝ᵥ ev i) ^ 2 ≤ u1 ⬝ᵥ u1 := bessel_eigvec_subset hH u1 S
    have hb2 : ∑ i ∈ S, (u2 ⬝ᵥ ev i) ^ 2 ≤ u2 ⬝ᵥ u2 := bessel_eigvec_subset hH u2 S
    have hb3 : ∑ i ∈ S, (u3 ⬝ᵥ ev i) ^ 2 ≤ u3 ⬝ᵥ u3 := bessel_eigvec_subset hH u3 S
    calc ∑ i ∈ S, q i
        ≤ ∑ i ∈ S, (7 + (u1 ⬝ᵥ ev i) ^ 2 +
            (1 / 2 : ℝ) * (u2 ⬝ᵥ ev i) ^ 2 + (u3 ⬝ᵥ ev i) ^ 2) := Finset.sum_le_sum hpt
      _ = 7 * (S.card : ℝ) + ∑ i ∈ S, (u1 ⬝ᵥ ev i) ^ 2 +
            (1 / 2 : ℝ) * ∑ i ∈ S, (u2 ⬝ᵥ ev i) ^ 2 +
            ∑ i ∈ S, (u3 ⬝ᵥ ev i) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ 7 * (S.card : ℝ) + u1 ⬝ᵥ u1 + (1 / 2 : ℝ) * (u2 ⬝ᵥ u2) + u3 ⬝ᵥ u3 := by
          linarith
      _ = 7 * (S.card : ℝ) + 16 := by rw [hu1_sq, hu2_sq, hu3_sq]; ring
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : Fin 19, q i ≤ dbar := fun i => by
      by_contra hlt; push Not at hlt
      have : i ∈ S := mem_filter.mpr ⟨mem_univ i, hlt⟩
      rw [hemp] at this; exact absurd this (Finset.notMem_empty i)
    have hq_all : ∑ i : Fin 19, (dbar - q i) = 0 := by
      have := hsum_zero
      have hneg : ∑ i : Fin 19, (dbar - q i) = -∑ i : Fin 19, (q i - dbar) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      linarith
    have heq_all : ∀ i : Fin 19, q i = dbar := fun i => by
      have h0 : dbar - q i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hall j)).mp hq_all i
          (mem_univ i)
      linarith
    have hle_u1 : signlessLaplacianEnergy G = 0 := by
      rw [hle_eq, hemp, Finset.sum_empty, mul_zero]
    have hzero_eig : ∑ i : Fin 19, |q i - dbar| = 0 := hle_u1
    -- Contradict via u1ᵀ Q u1 = 145 > 9 * (134/19)
    have hqu1 : u1 ⬝ᵥ (Q *ᵥ u1) = 145 := by
      rw [signless_quadForm_eq]
      have : ∑ u : Fin 19, ∑ v : Fin 19,
          (if G.Adj u v then (u1 u + u1 v) ^ 2 else 0) = 290 := by
        have hqR : ∀ u v : Fin 19,
            (if G.Adj u v then (u1 u + u1 v) ^ 2 else 0) =
            (((if pbAdjBool u v then
              (if u.val < 9 then 1 else 0) + (if v.val < 9 then 1 else 0)
              else 0) ^ 2 : ℕ) : ℝ) := by
          intro u v; dsimp [u1, G, petersenBarbell]
          by_cases h : pbAdjBool u v = true <;> by_cases hu : u.val < 9 <;>
            by_cases hv : v.val < 9 <;> norm_num [h, hu, hv]
        simp_rw [hqR]
        have hnat : ∑ u : Fin 19, ∑ v : Fin 19,
            (if pbAdjBool u v then
              (if u.val < 9 then 1 else 0) + (if v.val < 9 then 1 else 0) else 0) ^ 2 = 290 := by
          decide
        exact_mod_cast hnat
      rw [this]; norm_num
    -- Expand u1 in orthonormal eigenbasis: u1ᵀ Q u1 = ∑ q_i (u1·ev_i)^2 = dbar * ||u1||^2
    let ue : EuclideanSpace ℝ (Fin 19) := WithLp.toLp 2 u1
    have hQ_eq : u1 ⬝ᵥ (Q *ᵥ u1) = dbar * (u1 ⬝ᵥ u1) := by
      let b := hH.eigenvectorBasis
      have hdecomp : ue = ∑ i : Fin 19, (@inner ℝ _ _ (b i) ue) • b i := (b.sum_repr' ue).symm
      have hqu_ev : ∀ i : Fin 19, Q *ᵥ ev i = dbar • ev i := fun i => by
        have hm := hH.mulVec_eigenvectorBasis i
        have hqi : hH.eigenvalues i = dbar := heq_all i
        rw [hqi] at hm; exact hm
      have hu1_eq : u1 = ∑ i : Fin 19, (@inner ℝ _ _ (b i) ue) • ev i := by
        ext k; have := congr_arg (fun v : EuclideanSpace ℝ (Fin 19) => v k) hdecomp
        simpa [ue, ev, b] using this
      calc u1 ⬝ᵥ (Q *ᵥ u1)
          = u1 ⬝ᵥ (Q *ᵥ ∑ i : Fin 19, (@inner ℝ _ _ (b i) ue) • ev i) := by rw [hu1_eq]
        _ = u1 ⬝ᵥ ∑ i : Fin 19, (@inner ℝ _ _ (b i) ue) • (dbar • ev i) := by
            congr 1; rw [Matrix.mulVec_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Matrix.mulVec_smul, hqu_ev i]
        _ = dbar * (u1 ⬝ᵥ ∑ i : Fin 19, (@inner ℝ _ _ (b i) ue) • ev i) := by
            rw [show ∑ i : Fin 19, (@inner ℝ _ _ (b i) ue) • (dbar • ev i) =
                dbar • ∑ i : Fin 19, (@inner ℝ _ _ (b i) ue) • ev i by
              rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _
              rw [smul_comm], dotProduct_smul, smul_eq_mul]
        _ = dbar * (u1 ⬝ᵥ u1) := by rw [← hu1_eq]
    rw [hqu1, hdbar, hu1_sq] at hQ_eq
    norm_num at hQ_eq
  have hS_pos : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS_ne
  rw [hle_eq, petersenBarbell_indepNumber]
  have hsub : ∑ i ∈ S, (q i - dbar) = ∑ i ∈ S, q i - (S.card : ℝ) * dbar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsub, hdbar]
  norm_num
  linarith [hS_sum_le, hS_pos]

end SignlessLaplacianEnergyN19

end
