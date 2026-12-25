/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import LaplacianEnergyUnbounded
import Mathlib.Tactic

/-!
# Cazenave's Laplacian Energy Conjecture Disproved at `n = 20`

This module formalizes the minimal discovered counterexample to Cazenave's conjecture
`LE(G) ≥ 2 * (n - α(G))` (arXiv:2611.03879v2, Table 1 #40) at order **`n = 20`**
(compressing the previously reported `n = 27` threshold by 7 vertices):

$$G = K_8 \text{---} (K_{12} - 3 \cdot (K_4 - e)).$$

Properties proved unconditionally with zero floating-point arithmetic and zero `native_decide`:
1. `n20Graph` is connected and simple on `20` vertices with `80` edges (`avgDegree = 8`).
2. `indepNumber n20Graph = 4`.
3. On the codimension-`2` subspace `{x | ∑_{i<8} x_i = 0 ∧ ∑_{j≥8} x_j = 0}`,
   `xᵀ L x ≥ 8 ‖x‖²` (using the elementary 4-variable inequality for a diamond `K_4 - e`:
   `(a-b)² + (a-c)² + (a-d)² + (b-c)² + (b-d)² ≤ 4(a²+b²+c²+d²)`).
4. By `laplacianEnergy_lt_two_mul_codim_mul_avgDegree` with `r = 2`,
   `LE(n20Graph) < 2 * 2 * 8 = 32 = 2 * (20 - α(n20Graph))`.
-/

public section

namespace LaplacianEnergyN20

open SimpleGraph Matrix Finset LaplacianEnergyUnbounded

/-- Adjacency on `Fin 20` for `K_8 — (K_12 - 3 * (K_4 - e))`.
    Block `L = {0..7}` is `K_8`. Block `R = {8..19}` is partitioned into three 4-blocks
    `{8..11}`, `{12..15}`, `{16..19}`; inside each 4-block `(b, b+1, b+2, b+3)`, all edges
    are deleted except `(b+2, b+3)`. Bridge edge connects `0` and `10`. -/
def n20AdjBool (u v : Fin 20) : Bool :=
  let a := u.val
  let b := v.val
  if a == b then false
  else if a < 8 && b < 8 then true
  else if 8 ≤ a && 8 ≤ b then
    let ba := (a - 8) / 4
    let bb := (b - 8) / 4
    let ra := (a - 8) % 4
    let rb := (b - 8) % 4
    if ba != bb then true
    else (ra == 2 && rb == 3) || (ra == 3 && rb == 2)
  else (a == 0 && b == 10) || (a == 10 && b == 0)

/-- The `n = 20` counterexample graph `K_8 — (K_12 - 3 · diamond)`. -/
def n20Graph : SimpleGraph (Fin 20) where
  Adj u v := n20AdjBool u v = true
  symm := ⟨fun u v h => by
    have hsym : ∀ a b : Fin 20, n20AdjBool a b = n20AdjBool b a := by decide
    rw [hsym]; exact h⟩
  loopless := ⟨fun u h => by
    have hirr : ∀ a : Fin 20, n20AdjBool a a = false := by decide
    rw [hirr] at h; cases h⟩

instance decRel_n20Graph : DecidableRel n20Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (n20AdjBool u v = true))

/-- `n20Graph` is connected. -/
theorem n20Graph_connected : n20Graph.Connected := by
  have h010 : n20Graph.Adj ⟨0, by omega⟩ ⟨10, by omega⟩ := by decide
  have hto0 : ∀ u : Fin 20, n20Graph.Reachable ⟨0, by omega⟩ u := by
    intro u
    by_cases hL : u.val < 8
    · by_cases hu0 : u.val = 0
      · have : u = ⟨0, by omega⟩ := Fin.ext hu0; rw [this]
      · exact (show n20Graph.Adj ⟨0, by omega⟩ u by
          change n20AdjBool ⟨0, by omega⟩ u = true
          simp [n20AdjBool, hL, show (0 : ℕ) ≠ u.val by omega]).reachable
    · by_cases h10 : u.val = 10
      · have : u = ⟨10, by omega⟩ := Fin.ext h10; rw [this]; exact h010.reachable
      · by_cases hb0 : (u.val - 8) / 4 = 0
        · have h14 : n20Graph.Adj ⟨10, by omega⟩ ⟨14, by omega⟩ := by
            change n20AdjBool ⟨10, by omega⟩ ⟨14, by omega⟩ = true; simp [n20AdjBool]
          have h14u : n20Graph.Adj ⟨14, by omega⟩ u := by
            change n20AdjBool ⟨14, by omega⟩ u = true
            have : u.val = 8 ∨ u.val = 9 ∨ u.val = 11 := by omega
            rcases this with h | h | h
            · rw [show u = ⟨8, by omega⟩ from Fin.ext h]; simp [n20AdjBool]
            · rw [show u = ⟨9, by omega⟩ from Fin.ext h]; simp [n20AdjBool]
            · rw [show u = ⟨11, by omega⟩ from Fin.ext h]; simp [n20AdjBool]
          exact h010.reachable.trans (h14.reachable.trans h14u.reachable)
        · have h10u : n20Graph.Adj ⟨10, by omega⟩ u := by
            change n20AdjBool ⟨10, by omega⟩ u = true
            have hne : (10 : ℕ) ≠ u.val := by omega
            have hbn : (0 : ℕ) ≠ (u.val - 8) / 4 := by omega
            simp [n20AdjBool, hne, show 8 ≤ u.val by omega, hbn]
          exact h010.reachable.trans h10u.reachable
  exact {
    preconnected := fun u v => (hto0 u).symm.trans (hto0 v)
    nonempty := ⟨⟨0, by omega⟩⟩
  }

/-- `indepNumber n20Graph = 4`. -/
theorem n20Graph_indepNumber : indepNumber n20Graph = 4 := by
  classical
  apply le_antisymm
  · unfold indepNumber
    apply Finset.sup_le
    intro S hS
    have hind : IsIndepSet n20Graph S := (Finset.mem_filter.mp hS).2
    let SL := S.filter fun u : Fin 20 => u.val < 8
    let SR := S.filter fun u : Fin 20 => 8 ≤ u.val
    have hpart : S = SL ∪ SR := by
      ext u; simp only [SL, SR, mem_union, mem_filter]
      constructor
      · intro hu; by_cases h : u.val < 8
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, by omega⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hcL : SL.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
      by_contra hne
      have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
      have hadj : n20Graph.Adj u v := by
        change n20AdjBool u v = true
        simp [n20AdjBool, Fin.val_ne_of_ne hne, hu'.2, hv'.2]
      exact hind u hu'.1 v hv'.1 hadj
    have hsame_blk : ∀ u ∈ SR, ∀ v ∈ SR, (u.val - 8) / 4 = (v.val - 8) / 4 := by
      intro u hu v hv
      by_contra hne
      have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
      have hne_val : u.val ≠ v.val := by omega
      have hadj : n20Graph.Adj u v := by
        change n20AdjBool u v = true
        simp [n20AdjBool, hne_val, hu'.2, hv'.2, hne]
      exact hind u hu'.1 v hv'.1 hadj
    have hcR : SR.card ≤ 3 := by
      by_cases hempty : SR.Nonempty
      · obtain ⟨w, hw⟩ := hempty
        have hsub : SR ⊆ {⟨8 + 4 * ((w.val - 8) / 4), by omega⟩,
            ⟨8 + 4 * ((w.val - 8) / 4) + 1, by omega⟩,
            ⟨8 + 4 * ((w.val - 8) / 4) + 2, by omega⟩,
            ⟨8 + 4 * ((w.val - 8) / 4) + 3, by omega⟩} := by
          intro u hu
          have hblk := hsame_blk u hu w hw
          have hu8 : 8 ≤ u.val := (mem_filter.mp hu).2
          simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
        let b := (w.val - 8) / 4
        let v2 : Fin 20 := ⟨8 + 4 * b + 2, by omega⟩
        let v3 : Fin 20 := ⟨8 + 4 * b + 3, by omega⟩
        have h23 : n20Graph.Adj v2 v3 := by
          have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
          change n20AdjBool v2 v3 = true
          rcases hb with h | h | h <;> (dsimp [v2, v3]; simp [n20AdjBool, h])
        have hnotboth : ¬(v2 ∈ SR ∧ v3 ∈ SR) := fun ⟨h2, h3⟩ =>
          hind v2 (mem_filter.mp h2).1 v3 (mem_filter.mp h3).1 h23
        by_cases h2m : v2 ∈ SR
        · have h3nm : v3 ∉ SR := fun h3 => hnotboth ⟨h2m, h3⟩
          have hsub3 : SR ⊆ {⟨8 + 4 * b, by omega⟩,
              ⟨8 + 4 * b + 1, by omega⟩, v2} := by
            intro u hu
            have := hsub hu
            simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exfalso; apply h3nm; exact (show u = v3 from h) ▸ hu
          calc SR.card ≤ ({⟨8 + 4 * b, by omega⟩,
                  ⟨8 + 4 * b + 1, by omega⟩, v2} : Finset (Fin 20)).card := card_le_card hsub3
            _ ≤ 3 := by
                grw [card_insert_le, card_insert_le, card_singleton]
        · have hsub3 : SR ⊆ {⟨8 + 4 * b, by omega⟩,
              ⟨8 + 4 * b + 1, by omega⟩, v3} := by
            intro u hu
            have := hsub hu
            simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exfalso; apply h2m; exact (show u = v2 from h) ▸ hu
            · exact Or.inr (Or.inr h)
          calc SR.card ≤ ({⟨8 + 4 * b, by omega⟩,
                  ⟨8 + 4 * b + 1, by omega⟩, v3} : Finset (Fin 20)).card := card_le_card hsub3
            _ ≤ 3 := by
                grw [card_insert_le, card_insert_le, card_singleton]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; simp
    calc S.card = (SL ∪ SR).card := by rw [hpart]
      _ ≤ SL.card + SR.card := card_union_le _ _
      _ ≤ 4 := by omega
  · let I : Finset (Fin 20) :=
      {⟨1, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩}
    have hcard : I.card = 4 := by decide
    have hind : IsIndepSet n20Graph I := fun u hu v hv => by
      have : ∀ a ∈ I, ∀ b ∈ I, n20AdjBool a b = false := by decide
      change ¬(n20AdjBool u v = true)
      rw [this u hu v hv]; decide
    have hmem : I ∈ Finset.univ.powerset.filter (IsIndepSet n20Graph) :=
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ I), hind⟩
    calc 4 = I.card := hcard.symm
      _ ≤ indepNumber n20Graph := Finset.le_sup (f := Finset.card) hmem

/-- Exact average degree of `n20Graph` is `8` (`160 / 20`). -/
theorem n20Graph_avgDegree : avgDegree n20Graph = 8 := by
  have hsum : ∑ v : Fin 20, n20Graph.degree v = 160 := by
    have hdeg : ∀ v : Fin 20, n20Graph.degree v =
        (Finset.univ.filter fun w : Fin 20 => n20AdjBool v w = true).card := fun v => by
      rw [← n20Graph.card_neighborFinset_eq_degree]
      congr 1; ext w
      rw [SimpleGraph.mem_neighborFinset, mem_filter]
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    simp_rw [hdeg]
    decide
  unfold avgDegree
  have hsumR : ∑ v : Fin 20, (n20Graph.degree v : ℝ) = 160 := by exact_mod_cast hsum
  rw [hsumR]; norm_num

private lemma diamond_laplacian_le (a b c d : ℝ) :
    2 * ((a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2) ≤
      4 * (2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) := by
  nlinarith [sq_nonneg (a + b + c + d), sq_nonneg (c - d)]

private def n20Miss (x : Fin 20 → ℝ) (u v : Fin 20) : ℝ :=
  if 8 ≤ u.val ∧ 8 ≤ v.val ∧ !n20AdjBool u v && u != v then (x u - x v) ^ 2 else 0

private def n20Blk (b : Fin 3) : Finset (Fin 20) :=
  {⟨8 + 4 * b.val, by omega⟩, ⟨8 + 4 * b.val + 1, by omega⟩,
   ⟨8 + 4 * b.val + 2, by omega⟩, ⟨8 + 4 * b.val + 3, by omega⟩}

private lemma n20_blk_miss_le (x : Fin 20 → ℝ) (b : Fin 3) :
    ∑ u ∈ n20Blk b, ∑ v ∈ Finset.univ.filter (fun i : Fin 20 => 8 ≤ i.val),
      n20Miss x u v ≤ 8 * ∑ u ∈ n20Blk b, x u ^ 2 := by
  let Rset : Finset (Fin 20) := Finset.univ.filter fun i => 8 ≤ i.val
  let v0 : Fin 20 := ⟨8 + 4 * b.val, by omega⟩
  let v1 : Fin 20 := ⟨8 + 4 * b.val + 1, by omega⟩
  let v2 : Fin 20 := ⟨8 + 4 * b.val + 2, by omega⟩
  let v3 : Fin 20 := ⟨8 + 4 * b.val + 3, by omega⟩
  have hsub : n20Blk b ⊆ Rset := by
    intro u hu
    simp only [n20Blk, mem_insert, mem_singleton, Fin.ext_iff] at hu
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have heq_in : ∀ u ∈ n20Blk b,
      ∑ v ∈ Rset, n20Miss x u v = ∑ v ∈ n20Blk b, n20Miss x u v := by
    intro u hu; symm; apply Finset.sum_subset hsub; intro v hv hnot
    have hne_blk : (u.val - 8) / 4 ≠ (v.val - 8) / 4 := by
      intro hb
      have hu_b : (u.val - 8) / 4 = b.val := by
        simp only [n20Blk, mem_insert, mem_singleton, Fin.ext_iff] at hu; omega
      have hv8 : 8 ≤ v.val := (mem_filter.mp hv).2
      apply hnot
      simp only [n20Blk, mem_insert, mem_singleton, Fin.ext_iff]; omega
    have hu8 : 8 ≤ u.val := by
      simp only [n20Blk, mem_insert, mem_singleton, Fin.ext_iff] at hu; omega
    have hv8 : 8 ≤ v.val := (mem_filter.mp hv).2
    have hne : u ≠ v := fun h => hne_blk (by rw [h])
    have hadj : n20AdjBool u v = true := by
      simp [n20AdjBool, Fin.val_ne_of_ne hne, hu8, hv8, hne_blk]
    simp [n20Miss, hadj]
  have h01 : v0 ≠ v1 := fun h => by
    have := congr_arg Fin.val h; dsimp [v0, v1] at this; omega
  have h02 : v0 ≠ v2 := fun h => by
    have := congr_arg Fin.val h; dsimp [v0, v2] at this; omega
  have h03 : v0 ≠ v3 := fun h => by
    have := congr_arg Fin.val h; dsimp [v0, v3] at this; omega
  have h12 : v1 ≠ v2 := fun h => by
    have := congr_arg Fin.val h; dsimp [v1, v2] at this; omega
  have h13 : v1 ≠ v3 := fun h => by
    have := congr_arg Fin.val h; dsimp [v1, v3] at this; omega
  have h23 : v2 ≠ v3 := fun h => by
    have := congr_arg Fin.val h; dsimp [v2, v3] at this; omega
  have hsum4 : ∀ f : Fin 20 → ℝ, ∑ u ∈ n20Blk b, f u = f v0 + f v1 + f v2 + f v3 := by
    intro f
    change ∑ u ∈ ({v0, v1, v2, v3} : Finset (Fin 20)), f u = _
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
  rw [Finset.sum_congr rfl heq_in, hsum4, hsum4]
  simp_rw [hsum4]
  have hval : ∀ u ∈ ({v0, v1, v2, v3} : Finset (Fin 20)),
      ∀ v ∈ ({v0, v1, v2, v3} : Finset (Fin 20)),
      n20Miss x u v = if (u = v0 ∧ v ≠ v0) ∨ (u = v1 ∧ v ≠ v1) ∨
                    ((u = v2 ∨ u = v3) ∧ v ≠ v2 ∧ v ≠ v3) then
        (x u - x v) ^ 2 else 0 := by
    intro u hu v hv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp only [n20Miss, n20AdjBool, v0, v1, v2, v3,
        show (8 + 4 * b.val - 8) % 4 = 0 by omega,
        show (8 + 4 * b.val + 1 - 8) % 4 = 1 by omega,
        show (8 + 4 * b.val + 2 - 8) % 4 = 2 by omega,
        show (8 + 4 * b.val + 3 - 8) % 4 = 3 by omega,
        show (8 + 4 * b.val - 8) / 4 = b.val by omega,
        show (8 + 4 * b.val + 1 - 8) / 4 = b.val by omega,
        show (8 + 4 * b.val + 2 - 8) / 4 = b.val by omega,
        show (8 + 4 * b.val + 3 - 8) / 4 = b.val by omega,
        show ¬(8 + 4 * b.val < 8) by omega,
        show ¬(8 + 4 * b.val + 1 < 8) by omega,
        show ¬(8 + 4 * b.val + 2 < 8) by omega,
        show ¬(8 + 4 * b.val + 3 < 8) by omega,
        show 8 ≤ 8 + 4 * b.val by omega,
        show 8 ≤ 8 + 4 * b.val + 1 by omega,
        show 8 ≤ 8 + 4 * b.val + 2 by omega,
        show 8 ≤ 8 + 4 * b.val + 3 by omega,
        Fin.mk.injEq, beq_iff_eq, bne_iff_ne,
        Bool.not_false, Bool.true_and, ite_true] <;> simp
  have hd := diamond_laplacian_le (x v0) (x v1) (x v2) (x v3)
  have m00 := hval v0 (by simp) v0 (by simp)
  have m01 := hval v0 (by simp) v1 (by simp)
  have m02 := hval v0 (by simp) v2 (by simp)
  have m03 := hval v0 (by simp) v3 (by simp)
  have m10 := hval v1 (by simp) v0 (by simp)
  have m11 := hval v1 (by simp) v1 (by simp)
  have m12 := hval v1 (by simp) v2 (by simp)
  have m13 := hval v1 (by simp) v3 (by simp)
  have m20 := hval v2 (by simp) v0 (by simp)
  have m21 := hval v2 (by simp) v1 (by simp)
  have m22 := hval v2 (by simp) v2 (by simp)
  have m23 := hval v2 (by simp) v3 (by simp)
  have m30 := hval v3 (by simp) v0 (by simp)
  have m31 := hval v3 (by simp) v1 (by simp)
  have m32 := hval v3 (by simp) v2 (by simp)
  have m33 := hval v3 (by simp) v3 (by simp)
  simp only [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
    h12.symm, h13.symm, h23.symm, ne_eq, not_true_eq_false, not_false_eq_true,
    and_self, and_true, and_false, or_self,
    or_true, or_false, ite_true, ite_false]
    at m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33
  rw [m00, m01, m02, m03, m10, m11, m12, m13,
    m20, m21, m22, m23, m30, m31, m32, m33]
  linarith [hd,
    show (x v1 - x v0) ^ 2 = (x v0 - x v1) ^ 2 by ring,
    show (x v2 - x v0) ^ 2 = (x v0 - x v2) ^ 2 by ring,
    show (x v2 - x v1) ^ 2 = (x v1 - x v2) ^ 2 by ring,
    show (x v3 - x v0) ^ 2 = (x v0 - x v3) ^ 2 by ring,
    show (x v3 - x v1) ^ 2 = (x v1 - x v3) ^ 2 by ring]

/-- Spectral lower bound on the codimension-`2` zero-block-sum subspace:
    `xᵀ L(n20Graph) x ≥ 8 ‖x‖²`. -/
theorem n20Graph_quadForm_ge (x : Fin 20 → ℝ)
    (hL : ∑ i ∈ Finset.univ.filter (fun i : Fin 20 => i.val < 8), x i = 0)
    (hR : ∑ i ∈ Finset.univ.filter (fun i : Fin 20 => 8 ≤ i.val), x i = 0) :
    8 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (n20Graph.lapMatrix ℝ *ᵥ x) := by
  have hq := n20Graph.lapMatrix_toLinearMap₂' ℝ x
  rw [Matrix.toLinearMap₂'_apply'] at hq
  rw [hq]
  let Lset : Finset (Fin 20) := Finset.univ.filter fun i => i.val < 8
  let Rset : Finset (Fin 20) := Finset.univ.filter fun i => 8 ≤ i.val
  have hdisj : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hunion : (Finset.univ : Finset (Fin 20)) = Lset ∪ Rset := by
    ext i; simp only [Lset, Rset, mem_union, mem_filter, mem_univ, true_and]
    exact ⟨fun _ => by omega, fun _ => trivial⟩
  have hLsum : ∑ u ∈ Lset, ∑ v ∈ Lset,
      (if n20Graph.Adj u v then (x u - x v) ^ 2 else 0) =
      16 * ∑ u ∈ Lset, x u ^ 2 := by
    have hpt : ∀ u ∈ Lset, ∀ v ∈ Lset,
        (if n20Graph.Adj u v then (x u - x v) ^ 2 else 0) = (x u - x v) ^ 2 := by
      intro u hu v hv
      by_cases huv : u = v
      · subst huv; simp
      · have hadj : n20Graph.Adj u v := by
          change n20AdjBool u v = true
          simp [n20AdjBool, Fin.val_ne_of_ne huv, (mem_filter.mp hu).2, (mem_filter.mp hv).2]
        simp [hadj]
    have hcardL : Lset.card = 8 := by
      change (Finset.univ.filter fun i : Fin 20 => i.val < 8).card = 8; decide
    calc ∑ u ∈ Lset, ∑ v ∈ Lset, (if n20Graph.Adj u v then (x u - x v) ^ 2 else 0)
        = ∑ u ∈ Lset, ∑ v ∈ Lset, (x u - x v) ^ 2 :=
          Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpt u hu v hv
      _ = ∑ u ∈ Lset, ∑ v ∈ Lset, (x u ^ 2 - 2 * x u * x v + x v ^ 2) := by
          apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; ring
      _ = 2 * (Lset.card : ℝ) * ∑ u ∈ Lset, x u ^ 2 -
            2 * (∑ u ∈ Lset, x u) * (∑ v ∈ Lset, x v) := by
          have hs : ∀ u : Fin 20,
              ∑ v ∈ Lset, (x u ^ 2 - 2 * x u * x v + x v ^ 2) =
              (Lset.card : ℝ) * x u ^ 2 - 2 * x u * (∑ v ∈ Lset, x v) +
                ∑ v ∈ Lset, x v ^ 2 := fun u => by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              nsmul_eq_mul, ← Finset.mul_sum]
          simp_rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul]
          rw [← Finset.mul_sum]
          rw [show ∑ u ∈ Lset, 2 * x u * ∑ v ∈ Lset, x v =
              2 * (∑ u ∈ Lset, x u) * (∑ v ∈ Lset, x v) by
            rw [Finset.mul_sum]; simp_rw [← Finset.sum_mul, Finset.mul_sum]]
          ring
      _ = 16 * ∑ u ∈ Lset, x u ^ 2 := by rw [hcardL, hL]; push_cast; ring
  have hR_complete : ∑ u ∈ Rset, ∑ v ∈ Rset, (x u - x v) ^ 2 =
      24 * ∑ u ∈ Rset, x u ^ 2 := by
    have hcardR : Rset.card = 12 := by
      change (Finset.univ.filter fun i : Fin 20 => 8 ≤ i.val).card = 12; decide
    calc ∑ u ∈ Rset, ∑ v ∈ Rset, (x u - x v) ^ 2
        = ∑ u ∈ Rset, ∑ v ∈ Rset, (x u ^ 2 - 2 * x u * x v + x v ^ 2) := by
          apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; ring
      _ = 2 * (Rset.card : ℝ) * ∑ u ∈ Rset, x u ^ 2 -
            2 * (∑ u ∈ Rset, x u) * (∑ v ∈ Rset, x v) := by
          have hs : ∀ u : Fin 20,
              ∑ v ∈ Rset, (x u ^ 2 - 2 * x u * x v + x v ^ 2) =
              (Rset.card : ℝ) * x u ^ 2 - 2 * x u * (∑ v ∈ Rset, x v) +
                ∑ v ∈ Rset, x v ^ 2 := fun u => by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              nsmul_eq_mul, ← Finset.mul_sum]
          simp_rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul]
          rw [← Finset.mul_sum]
          rw [show ∑ u ∈ Rset, 2 * x u * ∑ v ∈ Rset, x v =
              2 * (∑ u ∈ Rset, x u) * (∑ v ∈ Rset, x v) by
            rw [Finset.mul_sum]; simp_rw [← Finset.sum_mul, Finset.mul_sum]]
          ring
      _ = 24 * ∑ u ∈ Rset, x u ^ 2 := by rw [hcardR, hR]; push_cast; ring
  have hRsum : ∑ u ∈ Rset, ∑ v ∈ Rset,
      (if n20Graph.Adj u v then (x u - x v) ^ 2 else 0) =
      ∑ u ∈ Rset, ∑ v ∈ Rset, (x u - x v) ^ 2 -
        ∑ u ∈ Rset, ∑ v ∈ Rset, n20Miss x u v := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u hu
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v hv
    have huR := (mem_filter.mp hu).2; have hvR := (mem_filter.mp hv).2
    by_cases huv : u = v
    · subst huv; simp [n20Miss]
    · by_cases hadj : n20Graph.Adj u v
      · have hb : n20AdjBool u v = true := hadj
        simp [n20Miss, hadj, hb]
      · have hb : n20AdjBool u v = false := Bool.eq_false_iff.mpr hadj
        simp [n20Miss, hadj, hb, huR, hvR, huv]
  have hmiss_le : ∑ u ∈ Rset, ∑ v ∈ Rset, n20Miss x u v ≤
      8 * ∑ u ∈ Rset, x u ^ 2 := by
    have hRpart : Rset = Finset.univ.biUnion n20Blk := by decide
    have hdisjB : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) n20Blk := by
      intro i _ j _ hne; change Disjoint (n20Blk i) (n20Blk j)
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
    let g : Fin 20 → ℝ := fun u => ∑ v ∈ Rset, n20Miss x u v
    have hg : ∑ u ∈ Rset, g u = ∑ b : Fin 3, ∑ u ∈ n20Blk b, g u := by
      rw [show ∑ u ∈ Rset, g u = ∑ u ∈ Finset.univ.biUnion n20Blk, g u by rw [hRpart],
        Finset.sum_biUnion hdisjB]
    have hsq : ∑ u ∈ Rset, x u ^ 2 = ∑ b : Fin 3, ∑ u ∈ n20Blk b, x u ^ 2 := by
      rw [show ∑ u ∈ Rset, x u ^ 2 =
            ∑ u ∈ Finset.univ.biUnion n20Blk, x u ^ 2 by rw [hRpart],
        Finset.sum_biUnion hdisjB]
    calc ∑ u ∈ Rset, g u
        = ∑ b : Fin 3, ∑ u ∈ n20Blk b, g u := hg
      _ ≤ ∑ b : Fin 3, 8 * ∑ u ∈ n20Blk b, x u ^ 2 :=
            Finset.sum_le_sum fun b _ => n20_blk_miss_le x b
      _ = 8 * ∑ u ∈ Rset, x u ^ 2 := by rw [← Finset.mul_sum, ← hsq]
  have hdrop : ∑ u ∈ Lset, ∑ v ∈ Lset,
        (if n20Graph.Adj u v then (x u - x v) ^ 2 else 0) +
      ∑ u ∈ Rset, ∑ v ∈ Rset,
        (if n20Graph.Adj u v then (x u - x v) ^ 2 else 0) ≤
      ∑ u : Fin 20, ∑ v : Fin 20,
        (if n20Graph.Adj u v then (x u - x v) ^ 2 else 0) := by
    rw [hunion, Finset.sum_union hdisj]
    apply add_le_add
    · apply Finset.sum_le_sum; intro u _
      rw [Finset.sum_union hdisj]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => by split_ifs <;> positivity)
    · apply Finset.sum_le_sum; intro u _
      rw [Finset.sum_union hdisj]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => by split_ifs <;> positivity)
  have hxx : x ⬝ᵥ x = ∑ u ∈ Lset, x u ^ 2 + ∑ u ∈ Rset, x u ^ 2 := by
    unfold dotProduct
    rw [hunion, Finset.sum_union hdisj]
    congr 1 <;> (apply Finset.sum_congr rfl; intro u _; ring)
  rw [hxx]
  linarith [hLsum, hRsum, hR_complete, hmiss_le, hdrop]

/-- **Cazenave's Conjecture `C5-N2b` Disproved at `n = 20`**:
    `LE(K_8 — (K_12 - 3 · diamond)) < 32 = 2 * (20 - α(K_8 — (K_12 - 3 · diamond)))`. -/
theorem cazenave_n2b_disproved_n20 :
    laplacianEnergy n20Graph < 2 * ((20 : ℝ) - (indepNumber n20Graph : ℝ)) := by
  let T : (Fin 20 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := {
    toFun := fun x i =>
      if i.val = 0 then ∑ u ∈ Finset.univ.filter (fun u : Fin 20 => u.val < 8), x u
      else ∑ u ∈ Finset.univ.filter (fun u : Fin 20 => 8 ≤ u.val), x u
    map_add' := fun x y => by
      ext i; simp only [Pi.add_apply]; split_ifs <;> rw [Finset.sum_add_distrib]
    map_smul' := fun c x => by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> rw [Finset.mul_sum]
  }
  have hbound := laplacianEnergy_lt_two_mul_codim_mul_avgDegree
    (by omega) (by omega) n20Graph n20Graph_connected T (fun x hx => by
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : Fin 20 => u.val < 8), x u = 0 := by
        simpa [T] using congr_fun hx ⟨0, by omega⟩
      have h1 : ∑ u ∈ Finset.univ.filter (fun u : Fin 20 => 8 ≤ u.val), x u = 0 := by
        simpa [T] using congr_fun hx ⟨1, by omega⟩
      rw [n20Graph_avgDegree]
      exact n20Graph_quadForm_ge x h0 h1)
  rw [n20Graph_avgDegree] at hbound
  rw [n20Graph_indepNumber]
  norm_num at hbound ⊢
  exact hbound

end LaplacianEnergyN20

end
