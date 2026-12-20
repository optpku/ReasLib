/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Optimization.AssignmentPolytope
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import ReasLib.LinearAlgebra.Dual.Kernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Facets of the assignment polytope

For `n ≥ 3`, the facets of the polytope of doubly stochastic matrices
are exactly the faces obtained by setting a single entry to zero.
An explicit matrix on each such face is strictly positive in all
other entries. Perturbations of that matrix identify the direction
space of the face as the kernel of coordinate evaluation inside the
space of matrices with zero row and column sums.

For `n = 2`, the facets are the two permutation-matrix endpoints
of the segment. The `n = 1` polytope has no facets.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.18.
-/

public section

open Set
open scoped BigOperators

namespace Assignment

/-- The coordinate face of the assignment polytope cut out by the equation `x (i, j) = 0`. -/
@[expose] def coordinateZeroFace (n : ℕ) (i j : Fin n) :
    Set ((Fin n × Fin n) → ℝ) :=
  polytope n ∩ {x | x (i, j) = 0}

/-- Membership in `coordinateZeroFace n i j` means belonging to the assignment
polytope and having vanishing `(i,j)`-coordinate. -/
theorem mem_coordinateZeroFace_iff
    {n : ℕ} {i j : Fin n} {x : (Fin n × Fin n) → ℝ} :
    x ∈ coordinateZeroFace n i j ↔ x ∈ polytope n ∧ x (i, j) = 0 := by
  rfl

/-- Every coordinate-zero face of the `2 × 2` assignment polytope is one
of the two permutation vertices. -/
theorem coordinateZeroFace_two_eq_singleton
    (i j : Fin 2) :
    coordinateZeroFace 2 i j =
      if i = j then {twoSwap} else {twoDiag} := by
  -- There are only four coordinates, so a case split reduces the face description to the
  -- one-parameter normal form above.
  fin_cases i <;> fin_cases j
  · ext x
    constructor
    · intro hx
      rcases (mem_polytope_two_iff.1 hx.1) with
        ⟨t, ht_nonneg, ht_le_one, hx00, hx01, hx10, hx11⟩
      have ht_zero : t = 0 := by simpa [hx00] using hx.2
      have hx_eq : x = twoSwap := by
        ext p
        rcases p with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp [twoSwap, hx00, hx01, hx10, hx11, ht_zero]
      simpa [hx_eq]
    · intro hx
      rcases Set.mem_singleton_iff.1 hx with rfl
      exact ⟨twoSwap_mem_polytope, by norm_num [twoSwap]⟩
  · ext x
    constructor
    · intro hx
      rcases (mem_polytope_two_iff.1 hx.1) with
        ⟨t, ht_nonneg, ht_le_one, hx00, hx01, hx10, hx11⟩
      have ht_one : t = 1 := by
        have hx01_zero : x (0, 1) = 0 := hx.2
        linarith [hx01_zero, hx01]
      have hx_eq : x = twoDiag := by
        ext p
        rcases p with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp [twoDiag, hx00, hx01, hx10, hx11, ht_one]
      simpa [hx_eq]
    · intro hx
      rcases Set.mem_singleton_iff.1 hx with rfl
      exact ⟨twoDiag_mem_polytope, by norm_num [twoDiag]⟩
  · ext x
    constructor
    · intro hx
      rcases (mem_polytope_two_iff.1 hx.1) with
        ⟨t, ht_nonneg, ht_le_one, hx00, hx01, hx10, hx11⟩
      have ht_one : t = 1 := by
        have hx10_zero : x (1, 0) = 0 := hx.2
        linarith [hx10_zero, hx10]
      have hx_eq : x = twoDiag := by
        ext p
        rcases p with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp [twoDiag, hx00, hx01, hx10, hx11, ht_one]
      simpa [hx_eq]
    · intro hx
      rcases Set.mem_singleton_iff.1 hx with rfl
      exact ⟨twoDiag_mem_polytope, by norm_num [twoDiag]⟩
  · ext x
    constructor
    · intro hx
      rcases (mem_polytope_two_iff.1 hx.1) with
        ⟨t, ht_nonneg, ht_le_one, hx00, hx01, hx10, hx11⟩
      have ht_zero : t = 0 := by
        have hx11_zero : x (1, 1) = 0 := hx.2
        linarith [hx11_zero, hx11]
      have hx_eq : x = twoSwap := by
        ext p
        rcases p with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp [twoSwap, hx00, hx01, hx10, hx11, ht_zero]
      simpa [hx_eq]
    · intro hx
      rcases Set.mem_singleton_iff.1 hx with rfl
      exact ⟨twoSwap_mem_polytope, by norm_num [twoSwap]⟩

/-- The diagonal permutation point is exposed in the `2 × 2`
assignment polytope by maximizing the `(0,0)`-coordinate. -/
theorem isExposed_singleton_twoDiag :
    IsExposed ℝ (polytope 2) ({twoDiag} : Set ((Fin 2 × Fin 2) → ℝ)) := by
  let l : StrongDual ℝ ((Fin 2 × Fin 2) → ℝ) := ContinuousLinearMap.proj (0, 0)
  have hface :
      ({twoDiag} : Set ((Fin 2 × Fin 2) → ℝ)) =
        l.toExposed (polytope 2) := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_singleton_iff.1 hx with rfl
      refine ⟨twoDiag_mem_polytope, ?_⟩
      intro y hy
      rcases mem_polytope_two_iff.1 hy with
        ⟨t, ht_nonneg, ht_le_one, hy00, hy01, hy10, hy11⟩
      simpa [l, hy00, twoDiag] using ht_le_one
    · intro hx
      have hx00_le : x (0, 0) ≤ 1 := by
        rcases mem_polytope_two_iff.1 hx.1 with
          ⟨t, ht_nonneg, ht_le_one, hx00, hx01, hx10, hx11⟩
        linarith
      have hx00_ge : 1 ≤ x (0, 0) := by
        simpa [l, twoDiag] using hx.2 twoDiag
          twoDiag_mem_polytope
      have hx00 : x (0, 0) = 1 := le_antisymm hx00_le hx00_ge
      rcases mem_polytope_two_iff.1 hx.1 with
        ⟨t, ht_nonneg, ht_le_one, hx00', hx01, hx10, hx11⟩
      have ht_one : t = 1 := by linarith [hx00, hx00']
      have hx_eq : x = twoDiag := by
        ext p
        rcases p with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp [twoDiag, hx00', hx01, hx10, hx11, ht_one]
      simpa [hx_eq]
  -- Rewriting the singleton as a maximizer set turns exposedness into the canonical mathlib fact.
  rw [hface]
  exact ContinuousLinearMap.toExposed.isExposed

/-- The off-diagonal permutation point is exposed in the `2 × 2`
assignment polytope by minimizing the `(0,0)`-coordinate. -/
theorem isExposed_singleton_twoSwap :
    IsExposed ℝ (polytope 2) ({twoSwap} : Set ((Fin 2 × Fin 2) → ℝ)) := by
  let l : StrongDual ℝ ((Fin 2 × Fin 2) → ℝ) := -ContinuousLinearMap.proj (0, 0)
  have hface :
      ({twoSwap} : Set ((Fin 2 × Fin 2) → ℝ)) =
        l.toExposed (polytope 2) := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_singleton_iff.1 hx with rfl
      refine ⟨twoSwap_mem_polytope, ?_⟩
      intro y hy
      rcases mem_polytope_two_iff.1 hy with
        ⟨t, ht_nonneg, ht_le_one, hy00, hy01, hy10, hy11⟩
      have ht_nonpos : -t ≤ 0 := by linarith
      simpa [l, hy00, twoSwap] using ht_nonpos
    · intro hx
      have hx00_nonneg : 0 ≤ x (0, 0) := by
        rcases mem_polytope_two_iff.1 hx.1 with
          ⟨t, ht_nonneg, ht_le_one, hx00, hx01, hx10, hx11⟩
        linarith [hx00]
      have hx00_nonpos : x (0, 0) ≤ 0 := by
        simpa [l, twoSwap] using hx.2 twoSwap
          twoSwap_mem_polytope
      have hx00 : x (0, 0) = 0 := le_antisymm hx00_nonpos hx00_nonneg
      rcases mem_polytope_two_iff.1 hx.1 with
        ⟨t, ht_nonneg, ht_le_one, hx00', hx01, hx10, hx11⟩
      have ht_zero : t = 0 := by linarith [hx00, hx00']
      have hx_eq : x = twoSwap := by
        ext p
        rcases p with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp [twoSwap, hx00', hx01, hx10, hx11, ht_zero]
      simpa [hx_eq]
  -- Rewriting the singleton as a maximizer set turns exposedness into the canonical mathlib fact.
  rw [hface]
  exact ContinuousLinearMap.toExposed.isExposed

/-- Each coordinate-zero face of the `2 × 2` assignment polytope is
exposed. -/
theorem isExposed_coordinateZeroFace_two
    (i j : Fin 2) :
    IsExposed ℝ (polytope 2) (coordinateZeroFace 2 i j) := by
  -- The four coordinate faces are exactly the two exposed permutation vertices.
  rw [coordinateZeroFace_two_eq_singleton]
  by_cases hij : i = j
  · simp [hij, isExposed_singleton_twoSwap]
  · simp [hij, isExposed_singleton_twoDiag]

/-- The only extreme points of the `2 × 2` assignment polytope are the
two permutation vertices. -/
theorem eq_twoDiag_or_twoSwap_of_mem_extremePoints_polytope_two
    {x : (Fin 2 × Fin 2) → ℝ}
    (hx : x ∈ (polytope 2).extremePoints ℝ) :
    x = twoDiag ∨ x = twoSwap := by
  rcases (mem_extremePoints_iff_left.1 hx) with ⟨hx_mem, hx_extreme⟩
  rcases mem_polytope_two_iff.1 hx_mem with
    ⟨t, ht_nonneg, ht_le_one, hx00, hx01, hx10, hx11⟩
  by_cases ht_zero : t = 0
  · -- The parameter value `t = 0` is exactly the off-diagonal permutation vertex.
    right
    ext p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [twoSwap, hx00, hx01, hx10, hx11, ht_zero]
  by_cases ht_one : t = 1
  · -- The parameter value `t = 1` is exactly the diagonal permutation vertex.
    left
    ext p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [twoDiag, hx00, hx01, hx10, hx11, ht_one]
  · -- Otherwise `0 < t < 1`, so `x` lies in the open segment joining the two permutation points.
    have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht_zero)
    have ht_lt_one : t < 1 := lt_of_le_of_ne ht_le_one ht_one
    have hx_open :
        x ∈ openSegment ℝ twoDiag twoSwap := by
      refine ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt_one, by linarith, ?_⟩
      ext p
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [twoDiag, twoSwap, hx00, hx01, hx10, hx11]
    have hdiag_eq : twoDiag = x := by
      exact hx_extreme twoDiag twoDiag_mem_polytope
        twoSwap twoSwap_mem_polytope hx_open
    have ht_eq_one : t = 1 := by
      simpa [twoDiag, hx00] using (congrArg (fun y ↦ y (0, 0)) hdiag_eq).symm
    exact (ht_one ht_eq_one).elim

/-- Every coordinate-zero face of the `2 × 2` assignment polytope is a
facet. -/
theorem isFacetOf_coordinateZeroFace_two
    (i j : Fin 2) :
    IsFacetOf (polytope 2) (coordinateZeroFace 2 i j) := by
  refine ⟨?_, isExposed_coordinateZeroFace_two i j, ?_⟩
  · -- Each coordinate face is one of the two singleton permutation vertices.
    rw [coordinateZeroFace_two_eq_singleton]
    by_cases hij : i = j <;> simp [hij]
  · -- The affine span of a singleton has zero-dimensional direction, while the ambient polytope
    -- has dimension one.
    have hface_dim :
        Module.finrank ℝ (affineSpan ℝ (coordinateZeroFace 2 i j)).direction = 0 := by
      rw [coordinateZeroFace_two_eq_singleton]
      by_cases hij : i = j <;> simp [hij, direction_affineSpan, vectorSpan_singleton]
    have hamb_dim :
        Module.finrank ℝ (affineSpan ℝ (polytope 2)).direction = 1 := by
      simpa using finrank_direction_affineSpan_polytope 2
    omega

/-- When `n = 1`, the assignment polytope has no facets. -/
theorem not_isFacetOf_polytope_one
    (F : Set ((Fin 1 × Fin 1) → ℝ)) :
    ¬ IsFacetOf (polytope 1) F := by
  intro hF
  rcases hF with ⟨hF_nonempty, hF_exposed, hcodim⟩
  have hdim :
      Module.finrank ℝ (affineSpan ℝ (polytope 1)).direction = 0 := by
    simpa using finrank_direction_affineSpan_polytope 1
  -- The codimension-one equation would force a natural number to satisfy `k + 1 = 0`.
  have : Module.finrank ℝ (affineSpan ℝ F).direction + 1 = 0 := by
    simpa [hdim] using hcodim
  omega

/-- When `n = 2`, the facets of the assignment polytope are exactly the
coordinate faces cut out by the inequalities `x i j ≥ 0`. -/
theorem isFacetOf_polytope_two_iff
    (F : Set ((Fin 2 × Fin 2) → ℝ)) :
    IsFacetOf (polytope 2) F ↔
      ∃ i j : Fin 2, F = coordinateZeroFace 2 i j := by
  constructor
  · intro hF
    rcases hF with ⟨hF_nonempty, hF_exposed, hF_codim⟩
    rcases hF_nonempty with ⟨x₀, hx₀F⟩
    have hamb_dim :
        Module.finrank ℝ (affineSpan ℝ (polytope 2)).direction = 1 := by
      simpa using finrank_direction_affineSpan_polytope 2
    have hF_dim :
        Module.finrank ℝ (affineSpan ℝ F).direction = 0 := by
      omega
    have hF_dir :
        (affineSpan ℝ F).direction = ⊥ := by
      simpa using (Submodule.finrank_eq_zero
        (R := ℝ) (S := (affineSpan ℝ F).direction)).1 hF_dim
    have hspan_eq :
        affineSpan ℝ F = affineSpan ℝ ({x₀} : Set ((Fin 2 × Fin 2) → ℝ)) := by
      -- Equal directions through a common point force the affine spans to coincide.
      refine (AffineSubspace.eq_iff_direction_eq_of_mem
        (mem_affineSpan ℝ hx₀F) (mem_affineSpan ℝ (Set.mem_singleton x₀))).2 ?_
      simpa [direction_affineSpan, vectorSpan_singleton] using hF_dir
    have hF_singleton : F = ({x₀} : Set ((Fin 2 × Fin 2) → ℝ)) := by
      -- Once the affine span collapses to a singleton, every point of the face equals `x₀`.
      ext x
      constructor
      · intro hx
        have hx_span : x ∈ affineSpan ℝ F := mem_affineSpan ℝ hx
        rw [hspan_eq, AffineSubspace.mem_affineSpan_singleton] at hx_span
        simpa [hx_span]
      · intro hx
        rcases Set.mem_singleton_iff.1 hx with rfl
        exact hx₀F
    have hx₀_extreme : x₀ ∈ (polytope 2).extremePoints ℝ := by
      have hsingleton_extreme : IsExtreme ℝ (polytope 2)
          ({x₀} : Set ((Fin 2 × Fin 2) → ℝ)) := by
        simpa [hF_singleton] using hF_exposed.isExtreme
      exact hsingleton_extreme.mem_extremePoints
    rcases eq_twoDiag_or_twoSwap_of_mem_extremePoints_polytope_two hx₀_extreme with hx₀_diag | hx₀_swap
    · -- The diagonal vertex is the coordinate face `x 0 1 = 0`.
      refine ⟨0, 1, ?_⟩
      calc
        F = ({twoDiag} : Set ((Fin 2 × Fin 2) → ℝ)) := by
          simpa [hx₀_diag] using hF_singleton
        _ = coordinateZeroFace 2 0 1 := by
          symm
          simpa using coordinateZeroFace_two_eq_singleton
            (0 : Fin 2) (1 : Fin 2)
    · -- The off-diagonal vertex is the coordinate face `x 0 0 = 0`.
      refine ⟨0, 0, ?_⟩
      calc
        F = ({twoSwap} : Set ((Fin 2 × Fin 2) → ℝ)) := by
          simpa [hx₀_swap] using hF_singleton
        _ = coordinateZeroFace 2 0 0 := by
          symm
          simpa using coordinateZeroFace_two_eq_singleton
            (0 : Fin 2) (0 : Fin 2)
  · rintro ⟨i, j, rfl⟩
    -- The reverse implication is exactly the coordinate-face facet lemma.
    exact isFacetOf_coordinateZeroFace_two i j

/-- The explicit coordinate-zero witness takes value `0` at `(i, j)`, value
`1 / (n - 1)` elsewhere on row `i` or column `j`, and value
`(n - 2) / (n - 1)^2` off that row and column. -/
@[expose] noncomputable def coordinateZeroFaceWitness (n : ℕ) (i j : Fin n) :
    (Fin n × Fin n) → ℝ :=
  fun p ↦
    if p.1 = i then
      if p.2 = j then 0 else (1 : ℝ) / (n - 1)
    else if p.2 = j then
      (1 : ℝ) / (n - 1)
    else
      (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ))

/-- The coordinate-face witness vanishes at the distinguished
coordinate. -/
theorem coordinateZeroFaceWitness_apply_self
    {n : ℕ} (i j : Fin n) :
    coordinateZeroFaceWitness n i j (i, j) = 0 := by
  -- The defining case split lands in the distinguished zero branch.
  simp [coordinateZeroFaceWitness]

/-- On the distinguished row away from the forced-zero coordinate, the
witness takes the value `1 / (n - 1)`. -/
theorem coordinateZeroFaceWitness_apply_row
    {n : ℕ} (i j c : Fin n) (hc : c ≠ j) :
    coordinateZeroFaceWitness n i j (i, c) = (1 : ℝ) / (n - 1) := by
  -- On row `i`, the only exceptional column is `j`.
  simp [coordinateZeroFaceWitness, hc]

/-- On the distinguished column away from the forced-zero coordinate,
the witness takes the value `1 / (n - 1)`. -/
theorem coordinateZeroFaceWitness_apply_col
    {n : ℕ} (i j r : Fin n) (hr : r ≠ i) :
    coordinateZeroFaceWitness n i j (r, j) = (1 : ℝ) / (n - 1) := by
  -- Off the distinguished row, the column `j` carries the larger compensating value.
  simp [coordinateZeroFaceWitness, hr]

/-- Away from the distinguished row and column, the witness takes the
uniform background value. -/
theorem coordinateZeroFaceWitness_apply_off
    {n : ℕ} (i j r c : Fin n) (hr : r ≠ i) (hc : c ≠ j) :
    coordinateZeroFaceWitness n i j (r, c) =
      (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ)) := by
  -- Outside the distinguished row and column, only the background branch remains.
  simp [coordinateZeroFaceWitness, hr, hc]

/-- The canonical coordinate-face witness is feasible and strictly
positive away from the forced-zero coordinate. -/
theorem coordinateZeroFaceWitness_mem
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    coordinateZeroFaceWitness n i j ∈ coordinateZeroFace n i j ∧
      ∀ p, p ≠ (i, j) → 0 < coordinateZeroFaceWitness n i j p :=
by
  have hnm1_nat_pos : 0 < n - 1 := by omega
  have hnm2_nat_pos : 0 < n - 2 := by omega
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnm1_nat_pos
  have hnm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast hnm2_nat_pos
  have hnm1_real_pos : 0 < (n : ℝ) - 1 := by
    simpa using hnm1_pos
  have hnm2_real_pos : 0 < (n : ℝ) - 2 := by
    simpa using hnm2_pos
  have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have hn1 : 1 ≤ n := by omega
    norm_num [Nat.cast_sub hn1]
  have hnm2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    have hn2 : 2 ≤ n := by omega
    norm_num [Nat.cast_sub hn2]
  have hnm1_ne : (n - 1 : ℝ) ≠ 0 := ne_of_gt hnm1_real_pos
  have hrow_val_pos : 0 < (1 : ℝ) / (n - 1) := by
    simpa using one_div_pos.mpr hnm1_real_pos
  have hbackground_pos :
      0 < (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ)) := by
    simpa using div_pos hnm2_real_pos (pow_pos hnm1_real_pos _)
  have hcard_erase : ∀ a : Fin n, (Finset.univ.erase a).card = n - 1 := by
    intro a
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_erase (s := Finset.univ) (a := a) (Finset.mem_univ a)
  constructor
  · refine ⟨?_, coordinateZeroFaceWitness_apply_self i j⟩
    rw [mem_polytope_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro r
      by_cases hr : r = i
      · subst r
        have hdecomp :
            ∑ c : Fin n, coordinateZeroFaceWitness n i j (i, c) =
              Finset.sum (Finset.univ.erase j)
                (fun c ↦ coordinateZeroFaceWitness n i j (i, c)) +
              coordinateZeroFaceWitness n i j (i, j) := by
          simpa using
            (Finset.sum_erase_add
              (s := Finset.univ)
              (f := fun c : Fin n ↦ coordinateZeroFaceWitness n i j (i, c))
              (a := j)
              (by simp)).symm
        have hsum_row :
            Finset.sum (Finset.univ.erase j)
                (fun c ↦ coordinateZeroFaceWitness n i j (i, c)) =
              Finset.sum (Finset.univ.erase j) (fun _ : Fin n ↦ (1 : ℝ) / (n - 1)) := by
          refine Finset.sum_congr rfl ?_
          intro c hc
          exact coordinateZeroFaceWitness_apply_row i j c
            ((Finset.mem_erase.mp hc).1)
        -- The distinguished row has `n - 1` equal positive entries and one forced zero.
        calc
          ∑ c : Fin n, coordinateZeroFaceWitness n i j (i, c) = _ := hdecomp
          _ = Finset.sum (Finset.univ.erase j) (fun _ ↦ ((1 : ℝ) / (n - 1))) + 0 := by
                rw [hsum_row, coordinateZeroFaceWitness_apply_self]
          _ = 1 := by
                simp [Finset.sum_const, hcard_erase j]
                field_simp [hnm1_ne]
                rw [hnm1_cast]
      · have hsum_off :
            Finset.sum (Finset.univ.erase j)
                (fun c ↦ coordinateZeroFaceWitness n i j (r, c)) =
              Finset.sum (Finset.univ.erase j)
                (fun _ : Fin n ↦ (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ))) := by
          refine Finset.sum_congr rfl ?_
          intro c hc
          exact coordinateZeroFaceWitness_apply_off i j r c hr
            ((Finset.mem_erase.mp hc).1)
        have hdecomp :
            ∑ c : Fin n, coordinateZeroFaceWitness n i j (r, c) =
              Finset.sum (Finset.univ.erase j)
                (fun c ↦ coordinateZeroFaceWitness n i j (r, c)) +
              coordinateZeroFaceWitness n i j (r, j) := by
          simpa using
            (Finset.sum_erase_add
              (s := Finset.univ)
              (f := fun c : Fin n ↦ coordinateZeroFaceWitness n i j (r, c))
              (a := j)
              (by simp)).symm
        -- Every other row has one compensating `1 / (n - 1)` entry in column `j`.
        calc
          ∑ c : Fin n, coordinateZeroFaceWitness n i j (r, c) = _ := hdecomp
          _ = Finset.sum (Finset.univ.erase j)
                (fun _ ↦ (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ))) +
                ((1 : ℝ) / (n - 1)) := by
                  rw [hsum_off, coordinateZeroFaceWitness_apply_col i j r hr]
          _ = 1 := by
                simp [Finset.sum_const, hcard_erase j]
                field_simp [hnm1_ne]
                nlinarith [hnm1_cast]
    · intro c
      by_cases hc : c = j
      · subst c
        have hdecomp :
            ∑ r : Fin n, coordinateZeroFaceWitness n i j (r, j) =
              Finset.sum (Finset.univ.erase i)
                (fun r ↦ coordinateZeroFaceWitness n i j (r, j)) +
              coordinateZeroFaceWitness n i j (i, j) := by
          simpa using
            (Finset.sum_erase_add
              (s := Finset.univ)
              (f := fun r : Fin n ↦ coordinateZeroFaceWitness n i j (r, j))
              (a := i)
              (by simp)).symm
        have hsum_col :
            Finset.sum (Finset.univ.erase i)
                (fun r ↦ coordinateZeroFaceWitness n i j (r, j)) =
              Finset.sum (Finset.univ.erase i) (fun _ : Fin n ↦ (1 : ℝ) / (n - 1)) := by
          refine Finset.sum_congr rfl ?_
          intro r hr
          exact coordinateZeroFaceWitness_apply_col i j r
            ((Finset.mem_erase.mp hr).1)
        -- The distinguished column is symmetric to the distinguished row.
        calc
          ∑ r : Fin n, coordinateZeroFaceWitness n i j (r, j) = _ := hdecomp
          _ = Finset.sum (Finset.univ.erase i) (fun _ ↦ ((1 : ℝ) / (n - 1))) + 0 := by
                rw [hsum_col, coordinateZeroFaceWitness_apply_self]
          _ = 1 := by
                simp [Finset.sum_const, hcard_erase i]
                field_simp [hnm1_ne]
                rw [hnm1_cast]
      · have hsum_off :
            Finset.sum (Finset.univ.erase i)
                (fun r ↦ coordinateZeroFaceWitness n i j (r, c)) =
              Finset.sum (Finset.univ.erase i)
                (fun _ : Fin n ↦ (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ))) := by
          refine Finset.sum_congr rfl ?_
          intro r hr
          exact coordinateZeroFaceWitness_apply_off i j r c
            ((Finset.mem_erase.mp hr).1) hc
        have hdecomp :
            ∑ r : Fin n, coordinateZeroFaceWitness n i j (r, c) =
              Finset.sum (Finset.univ.erase i)
                (fun r ↦ coordinateZeroFaceWitness n i j (r, c)) +
              coordinateZeroFaceWitness n i j (i, c) := by
          simpa using
            (Finset.sum_erase_add
              (s := Finset.univ)
              (f := fun r : Fin n ↦ coordinateZeroFaceWitness n i j (r, c))
              (a := i)
              (by simp)).symm
        -- Every other column has one compensating `1 / (n - 1)` entry in row `i`.
        calc
          ∑ r : Fin n, coordinateZeroFaceWitness n i j (r, c) = _ := hdecomp
          _ = Finset.sum (Finset.univ.erase i)
                (fun _ ↦ (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ))) +
                ((1 : ℝ) / (n - 1)) := by
                  rw [hsum_off, coordinateZeroFaceWitness_apply_row i j c hc]
          _ = 1 := by
                simp [Finset.sum_const, hcard_erase i]
                field_simp [hnm1_ne]
                nlinarith [hnm1_cast]
    · intro r c
      by_cases hr : r = i
      · subst hr
        by_cases hc : c = j
        · subst hc
          simp [coordinateZeroFaceWitness]
        · -- Off the forced-zero coordinate in row `i`, the witness is the positive edge value.
          exact le_of_lt (by simpa [coordinateZeroFaceWitness, hc] using hrow_val_pos)
      · by_cases hc : c = j
        · -- Off the forced-zero coordinate in column `j`, the witness is again the edge value.
          exact le_of_lt (by simpa [coordinateZeroFaceWitness, hr, hc]
            using hrow_val_pos)
        · -- Everywhere else the witness takes the positive background value.
          exact le_of_lt (by
            simpa [coordinateZeroFaceWitness, hr, hc] using hbackground_pos)
  · intro p hp
    rcases p with ⟨r, c⟩
    by_cases hr : r = i
    · subst hr
      have hc : c ≠ j := by
        intro hc
        apply hp
        ext <;> simp [hc]
      -- Away from the distinguished column in row `i`, the witness is `1 / (n - 1)`.
      simpa [coordinateZeroFaceWitness, hc] using hrow_val_pos
    · by_cases hc : c = j
      · -- Away from the distinguished row in column `j`, the witness is also `1 / (n - 1)`.
        simpa [coordinateZeroFaceWitness, hr, hc] using hrow_val_pos
      · -- Off the distinguished row and column, the witness takes the positive background value.
        simpa [coordinateZeroFaceWitness, hr, hc] using hbackground_pos

/-- Every off-coordinate entry of the canonical witness is bounded below
by the background value `(n - 2) / (n - 1)^2`. -/
theorem le_coordinateZeroFaceWitness_of_ne
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) {p : Fin n × Fin n}
    (hp : p ≠ (i, j)) :
    (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ)) ≤ coordinateZeroFaceWitness n i j p := by
  have hn_gt_two : (2 : ℝ) < n := by
    exact_mod_cast (show 2 < n by omega)
  have hnm1_pos : 0 < (n : ℝ) - 1 := by
    linarith
  have hbackground_le_row_or_col :
      (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ)) ≤ (1 : ℝ) / (n - 1) := by
    -- The background value is the minimum because the row/column value exceeds it by
    -- `1 / (n - 1)^2`.
    have hdiff :
        (1 : ℝ) / (n - 1) - (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ)) =
          (1 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ)) := by
      field_simp [hnm1_pos.ne']
      ring
    have hnonneg :
        0 ≤ (1 : ℝ) / (n - 1) - (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ)) := by
      rw [hdiff]
      positivity
    linarith
  rcases p with ⟨r, c⟩
  -- Away from `(i,j)`, the witness takes either the row/column value or the background value.
  by_cases hr : r = i
  · subst hr
    have hc : c ≠ j := by
      intro hc
      apply hp
      ext <;> simp [hc]
    simpa [coordinateZeroFaceWitness, hc] using hbackground_le_row_or_col
  · by_cases hc : c = j
    · simpa [coordinateZeroFaceWitness, hr, hc] using hbackground_le_row_or_col
    · simpa [coordinateZeroFaceWitness, hr, hc]

/-- For `n ≥ 3`, the coordinate-zero face contains a point that is strictly positive
at every other coordinate. -/
theorem exists_mem_coordinateZeroFace_pos_off
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ x0 : (Fin n × Fin n) → ℝ,
      x0 ∈ coordinateZeroFace n i j ∧
        ∀ p, p ≠ (i, j) → 0 < x0 p :=
by
  refine ⟨coordinateZeroFaceWitness n i j, ?_⟩
  exact coordinateZeroFaceWitness_mem hn i j

/-- For `n ≥ 3`, every coordinate-zero face contains an explicit point,
so it is nonempty. -/
theorem coordinateZeroFace_nonempty_of_three_le
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (coordinateZeroFace n i j).Nonempty := by
  -- The explicit witness lies in the coordinate face.
  rcases exists_mem_coordinateZeroFace_pos_off hn i j with ⟨x0, hx0, -⟩
  exact ⟨x0, hx0⟩

/-- For `n ≥ 3`, each coordinate-zero face is exposed by minimizing the
corresponding coordinate. -/
theorem isExposed_coordinateZeroFace_of_three_le
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    IsExposed ℝ (polytope n) (coordinateZeroFace n i j) := by
  let l : StrongDual ℝ ((Fin n × Fin n) → ℝ) := -ContinuousLinearMap.proj (i, j)
  have hface :
      coordinateZeroFace n i j = l.toExposed (polytope n) := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro y hy
      rcases mem_polytope_iff.1 hy with ⟨-, -, hy_nonneg⟩
      -- Every feasible point has nonnegative `(i,j)`-coordinate, so `-proj (i,j)` is maximized at
      -- the zero face.
      have hx_le_y : x (i, j) ≤ y (i, j) := by
        rw [hx.2]
        exact hy_nonneg i j
      simpa [l] using hx_le_y
    · intro hx
      rcases exists_mem_coordinateZeroFace_pos_off hn i j with ⟨x0, hx0, -⟩
      rcases mem_polytope_iff.1 hx.1 with ⟨-, -, hx_nonneg⟩
      have hx_nonpos : x (i, j) ≤ 0 := by
        -- Comparing `x` with the explicit zero-face witness forces the maximizing coordinate to
        -- vanish.
        have hx0_le : l x0 ≤ l x := hx.2 x0 hx0.1
        have hx_compare : x (i, j) ≤ x0 (i, j) := by
          simpa [l] using hx0_le
        calc
          x (i, j) ≤ x0 (i, j) := hx_compare
          _ = 0 := hx0.2
      exact ⟨hx.1, le_antisymm hx_nonpos (hx_nonneg i j)⟩
  -- Rewriting as a canonical maximizer set turns exposedness into the standard fact.
  rw [hface]
  exact ContinuousLinearMap.toExposed.isExposed

/-- Every point of the affine span of a coordinate-zero face still has
vanishing distinguished coordinate. -/
theorem affineSpan_coordinateZeroFace_subset_coordinateHyperplane
    {n : ℕ} (i j : Fin n) :
    (affineSpan ℝ (coordinateZeroFace n i j) : Set ((Fin n × Fin n) → ℝ)) ⊆
      {x | x (i, j) = 0} := by
  intro x hx
  refine affineSpan_induction (k := ℝ) (s := coordinateZeroFace n i j)
    (p := fun y : (Fin n × Fin n) → ℝ ↦ y (i, j) = 0) hx ?_ ?_
  · intro y hy
    exact hy.2
  · intro c u v w hu hv hw
    -- The coordinate equation is affine, so it persists across affine combinations.
    simp [hu, hv, hw]

/-- For `n ≥ 3`, the direction of a coordinate-zero face lies in the
assignment tangent space and in the kernel of the distinguished coordinate projection. -/
private theorem direction_coordinateZeroFace_le_tangentSpace_inf_ker
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (affineSpan ℝ (coordinateZeroFace n i j)).direction ≤
      tangentSpace n ⊓
        LinearMap.ker (ContinuousLinearMap.proj (i, j)).toLinearMap := by
  have hsubset :
      coordinateZeroFace n i j ⊆ polytope n := by
    intro x hx
    exact hx.1
  have h_aff_le :
      affineSpan ℝ (coordinateZeroFace n i j) ≤
        affineSpan ℝ (polytope n) := by
    exact affineSpan_mono ℝ hsubset
  intro v hv
  refine ⟨(AffineSubspace.direction_le h_aff_le) hv, ?_⟩
  rcases coordinateZeroFace_nonempty_of_three_le hn i j with ⟨x0, hx0⟩
  have hx0_aff : x0 ∈ affineSpan ℝ (coordinateZeroFace n i j) :=
    subset_affineSpan ℝ _ hx0
  rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx0_aff] at hv
  rcases hv with ⟨x, hx_aff, rfl⟩
  -- Both endpoints of the difference already lie on the coordinate hyperplane.
  have hx_zero :
      x (i, j) = 0 :=
    affineSpan_coordinateZeroFace_subset_coordinateHyperplane i j hx_aff
  have hx0_zero : x0 (i, j) = 0 := hx0.2
  change (x - x0) (i, j) = 0
  simp [hx_zero, hx0_zero]

/-- Every coordinate absolute value is bounded by the total absolute
sum over all coordinates. -/
private theorem abs_apply_le_sum_abs
    {n : ℕ} (v : (Fin n × Fin n) → ℝ) (p : Fin n × Fin n) :
    |v p| ≤ ∑ q : Fin n × Fin n, |v q| := by
  exact Finset.single_le_sum (fun q _ ↦ abs_nonneg (v q)) (Finset.mem_univ p)

/-- The canonical coordinate-face witness admits a small perturbation
inside the same coordinate face along every tangent vector with `v (i,j) = 0`. -/
theorem exists_pos_add_smul_mem_coordinateZeroFace
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) {v : (Fin n × Fin n) → ℝ}
    (hv_row : ∀ r : Fin n, ∑ c : Fin n, v (r, c) = 0)
    (hv_col : ∀ c : Fin n, ∑ r : Fin n, v (r, c) = 0)
    (hvij : v (i, j) = 0) :
    ∃ ε : ℝ, 0 < ε ∧
      coordinateZeroFaceWitness n i j + ε • v ∈
        coordinateZeroFace n i j := by
  let background : ℝ := (n - 2 : ℝ) / ((n - 1 : ℝ) ^ (2 : ℕ))
  let C : ℝ := ∑ q : Fin n × Fin n, |v q|
  let ε : ℝ := background / (C + 1)
  have hnm1_nat_pos : 0 < n - 1 := by
    omega
  have hnm2_nat_pos : 0 < n - 2 := by
    omega
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnm1_nat_pos
  have hnm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast hnm2_nat_pos
  have hbackground_pos : 0 < background := by
    dsimp [background]
    have hnm1_real_pos : 0 < (n : ℝ) - 1 := by
      simpa using hnm1_pos
    have hnm2_real_pos : 0 < (n : ℝ) - 2 := by
      simpa using hnm2_pos
    simpa using div_pos hnm2_real_pos (pow_pos hnm1_real_pos _)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun q hq ↦ abs_nonneg (v q)
  have hC_plus_pos : 0 < C + 1 := by
    linarith
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact div_pos hbackground_pos hC_plus_pos
  have hx0_face :
      coordinateZeroFaceWitness n i j ∈ coordinateZeroFace n i j :=
    (coordinateZeroFaceWitness_mem hn i j).1
  have hcoord :
      ∀ p : Fin n × Fin n, ε * |v p| ≤ coordinateZeroFaceWitness n i j p := by
    intro p
    by_cases hp : p = (i, j)
    · subst p
      -- The distinguished coordinate stays fixed because both the witness and the direction vanish
      -- there.
      simp [ε, coordinateZeroFaceWitness_apply_self, hvij]
    · have habs : |v p| ≤ C := by
        simpa [C] using abs_apply_le_sum_abs v p
      have hmul1 : ε * |v p| ≤ ε * C := by
        exact mul_le_mul_of_nonneg_left habs (le_of_lt hε_pos)
      have hmul2 : ε * C ≤ ε * (C + 1) := by
        have hC_le : C ≤ C + 1 := by
          linarith
        exact mul_le_mul_of_nonneg_left hC_le (le_of_lt hε_pos)
      have hε_mul : ε * (C + 1) = background := by
        dsimp [ε]
        field_simp [hC_plus_pos.ne']
      calc
        ε * |v p| ≤ ε * C := hmul1
        _ ≤ ε * (C + 1) := hmul2
        _ = background := hε_mul
        _ ≤ coordinateZeroFaceWitness n i j p := by
              simpa [background] using
                le_coordinateZeroFaceWitness_of_ne hn i j hp
  have hmem_poly :
      coordinateZeroFaceWitness n i j + ε • v ∈ polytope n := by
    -- All nonnegativity checks have been isolated into the coordinatewise bound `hcoord`.
    exact add_smul_mem_polytope hx0_face.1 (le_of_lt hε_pos) hv_row hv_col hcoord
  refine ⟨ε, hε_pos, ?_⟩
  refine ⟨hmem_poly, ?_⟩
  -- The forced-zero coordinate remains zero because `v (i,j) = 0`.
  simp [coordinateZeroFaceWitness_apply_self, hvij]

/-- The kernel cut inside the assignment tangent space is contained in
the direction of the corresponding coordinate-zero face. -/
private theorem tangentSpace_inf_ker_le_direction_coordinateZeroFace
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    tangentSpace n ⊓
        LinearMap.ker (ContinuousLinearMap.proj (i, j)).toLinearMap ≤
      (affineSpan ℝ (coordinateZeroFace n i j)).direction := by
  intro v hv
  rcases hv with ⟨hv_tangent, hv_proj⟩
  have hx0_face :
      coordinateZeroFaceWitness n i j ∈ coordinateZeroFace n i j :=
    (coordinateZeroFaceWitness_mem hn i j).1
  have hv_kernel :
      v ∈ LinearMap.ker (Matrix.rowColumnSumMatrix n).mulVecLin := by
    -- Every tangent vector of the assignment polytope has zero row and column sums.
    exact
      direction_polytope_le_kernel n
        (coordinateZeroFaceWitness n i j) hx0_face.1 hv_tangent
  have hv_rowcol :
      (∀ r : Fin n, ∑ c : Fin n, v (r, c) = 0) ∧
        (∀ c : Fin n, ∑ r : Fin n, v (r, c) = 0) := by
    have hv_kernel_eq : Matrix.mulVec (Matrix.rowColumnSumMatrix n) v = 0 := by
      simpa [LinearMap.mem_ker] using hv_kernel
    exact (Matrix.rowColumnSumMatrix_mulVec_zero_iff).1 hv_kernel_eq
  have hvij : v (i, j) = 0 := by
    -- The second kernel condition is exactly the vanishing distinguished coordinate.
    simpa [LinearMap.mem_ker] using hv_proj
  obtain ⟨ε, hε_pos, hpert_mem⟩ :=
    exists_pos_add_smul_mem_coordinateZeroFace hn i j
      hv_rowcol.1 hv_rowcol.2 hvij
  have hx0_aff :
      coordinateZeroFaceWitness n i j ∈
        affineSpan ℝ (coordinateZeroFace n i j) :=
    subset_affineSpan ℝ _ hx0_face
  have hpert_aff :
      coordinateZeroFaceWitness n i j + ε • v ∈
        affineSpan ℝ (coordinateZeroFace n i j) :=
    subset_affineSpan ℝ _ hpert_mem
  have hscaled :
      ε • v ∈ (affineSpan ℝ (coordinateZeroFace n i j)).direction := by
    -- The perturbation point and the witness differ by the scaled direction `ε • v`.
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx0_aff]
    refine ⟨coordinateZeroFaceWitness n i j + ε • v, hpert_aff, ?_⟩
    ext p
    simp [vsub_eq_sub]
  have hrescaled :
      ε⁻¹ • (ε • v) ∈ (affineSpan ℝ (coordinateZeroFace n i j)).direction := by
    exact Submodule.smul_mem _ _ hscaled
  -- Rescaling by `ε⁻¹` recovers the original tangent vector.
  simpa [smul_smul, hε_pos.ne', inv_mul_cancel] using hrescaled

/-- For `n ≥ 3`, the direction of a coordinate-zero face is exactly the
assignment tangent space cut by the vanishing coordinate projection. -/
theorem direction_coordinateZeroFace_eq_tangentSpace_inf_ker
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (affineSpan ℝ (coordinateZeroFace n i j)).direction =
      tangentSpace n ⊓
        LinearMap.ker (ContinuousLinearMap.proj (i, j)).toLinearMap := by
  refine le_antisymm
    (direction_coordinateZeroFace_le_tangentSpace_inf_ker hn i j)
    (tangentSpace_inf_ker_le_direction_coordinateZeroFace hn i j)

/-- In `Fin n` with `n ≥ 2`, every index has a distinct companion. -/
private theorem exists_distinct_index
    {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ k : Fin n, k ≠ i := by
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  by_cases hi : i = k0
  · refine ⟨k1, ?_⟩
    intro hk
    have : (1 : ℕ) = 0 := by
      simpa [k0, k1] using congrArg Fin.val (hk.trans hi)
    omega
  · refine ⟨k0, ?_⟩
    intro hk
    exact hi hk.symm

/-- For `n ≥ 3`, each coordinate-zero face of the assignment polytope
is a facet. -/
theorem isFacetOf_coordinateZeroFace_of_three_le
    {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    IsFacetOf (polytope n) (coordinateZeroFace n i j) := by
  refine ⟨coordinateZeroFace_nonempty_of_three_le hn i j,
    isExposed_coordinateZeroFace_of_three_le hn i j, ?_⟩
  have htwo : 2 ≤ n := by
    omega
  obtain ⟨r, hr⟩ := exists_distinct_index htwo i
  obtain ⟨c, hc⟩ := exists_distinct_index htwo j
  let w : (Fin n × Fin n) → ℝ := Matrix.rectangleDirection n i r j c
  have hw_mem : w ∈ tangentSpace n := by
    -- A `2 × 2` rectangle move always stays inside the tangent space.
    simpa [w] using
      rectangleDirection_mem_tangentSpace hn i r j c hr.symm hc.symm
  have hw_eval : w (i, j) = 1 := by
    -- The chosen rectangle move has value `1` at the distinguished coordinate.
    change Matrix.rectangleDirection n i r j c (i, j) = 1
    simp [Matrix.rectangleDirection, hr, hc]
  have hcodim :
      Module.finrank ℝ
          ↥(tangentSpace n ⊓
            LinearMap.ker (ContinuousLinearMap.proj (i, j)).toLinearMap) + 1 =
        Module.finrank ℝ ↥(tangentSpace n) := by
    exact _root_.submodule_finrank_inf_ker_add_one_of_eval_one
      (D := tangentSpace n)
      (L := (ContinuousLinearMap.proj (i, j)).toLinearMap) hw_mem (by simpa using hw_eval)
  have hdir_eq := direction_coordinateZeroFace_eq_tangentSpace_inf_ker hn i j
  -- The direction computation turns the kernel-cut codimension statement into the facet one.
  have hcodim' :
      Module.finrank ℝ ↥((affineSpan ℝ (coordinateZeroFace n i j)).direction) + 1 =
        Module.finrank ℝ ↥(tangentSpace n) := by
    rw [hdir_eq]
    exact hcodim
  simpa [tangentSpace] using hcodim'

/-- A strictly positive feasible point admits symmetric feasible
perturbations along every direction with zero row and column sums. -/
theorem exists_pos_signed_perturbation_of_pos
    {n : ℕ} (hn : 0 < n) {x0 v : (Fin n × Fin n) → ℝ}
    (hx0 : x0 ∈ polytope n)
    (hx0_pos : ∀ p : Fin n × Fin n, 0 < x0 p)
    (hv_row : ∀ r : Fin n, ∑ c : Fin n, v (r, c) = 0)
    (hv_col : ∀ c : Fin n, ∑ r : Fin n, v (r, c) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ x0 + ε • v ∈ polytope n ∧ x0 - ε • v ∈ polytope n :=
by
  let p0 : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  have huniv_nonempty : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨p0, by simp⟩
  let m : ℝ := Finset.inf' Finset.univ huniv_nonempty x0
  let C : ℝ := ∑ q : Fin n × Fin n, |v q|
  let ε : ℝ := m / (C + 1)
  have hm_pos : 0 < m := by
    -- The minimum of finitely many positive coordinates is still positive.
    dsimp [m]
    exact (Finset.lt_inf'_iff (s := Finset.univ) (H := huniv_nonempty) (f := x0) (a := 0)).2
      fun p hp ↦ hx0_pos p
  have hm_le : ∀ p : Fin n × Fin n, m ≤ x0 p := by
    intro p
    dsimp [m]
    exact Finset.inf'_le _ (by simp)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun q hq ↦ abs_nonneg (v q)
  have hC_plus_pos : 0 < C + 1 := by
    linarith
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact div_pos hm_pos hC_plus_pos
  have hcoord : ∀ p : Fin n × Fin n, ε * |v p| ≤ x0 p := by
    intro p
    have habs : |v p| ≤ C := by
      simpa [C] using abs_apply_le_sum_abs v p
    have hmul1 : ε * |v p| ≤ ε * C := by
      exact mul_le_mul_of_nonneg_left habs (le_of_lt hε_pos)
    have hmul2 : ε * C ≤ ε * (C + 1) := by
      have hC_le : C ≤ C + 1 := by linarith
      exact mul_le_mul_of_nonneg_left hC_le (le_of_lt hε_pos)
    have hε_mul : ε * (C + 1) = m := by
      dsimp [ε]
      field_simp [hC_plus_pos.ne']
    calc
      ε * |v p| ≤ ε * C := hmul1
      _ ≤ ε * (C + 1) := hmul2
      _ = m := hε_mul
      _ ≤ x0 p := hm_le p
  have hplus_mem : x0 + ε • v ∈ polytope n := by
    -- The coordinatewise lower bound makes the positive perturbation feasible.
    exact add_smul_mem_polytope hx0 (le_of_lt hε_pos) hv_row hv_col hcoord
  have hneg_row : ∀ r : Fin n, ∑ c : Fin n, (-v) (r, c) = 0 := by
    intro r
    have hrow := congrArg Neg.neg (hv_row r)
    simpa [Finset.sum_neg_distrib] using hrow
  have hneg_col : ∀ c : Fin n, ∑ r : Fin n, (-v) (r, c) = 0 := by
    intro c
    have hcol := congrArg Neg.neg (hv_col c)
    simpa [Finset.sum_neg_distrib] using hcol
  have hminus_mem : x0 + ε • (-v) ∈ polytope n := by
    -- The negative perturbation is the same argument applied to `-v`.
    exact add_smul_mem_polytope hx0 (le_of_lt hε_pos) hneg_row hneg_col <| by
      intro p
      simpa using hcoord p
  refine ⟨ε, hε_pos, hplus_mem, ?_⟩
  simpa [sub_eq_add_neg] using hminus_mem

/-- An exposed face of the assignment polytope that contains a strictly
positive point must equal the whole polytope. -/
theorem eq_polytope_of_isExposed_of_pos
    {n : ℕ} (hn : 0 < n) {F : Set ((Fin n × Fin n) → ℝ)} {x0 : (Fin n × Fin n) → ℝ}
    (hF_exposed : IsExposed ℝ (polytope n) F)
    (hF_nonempty : F.Nonempty) (hx0F : x0 ∈ F)
    (hx0_pos : ∀ p : Fin n × Fin n, 0 < x0 p) :
    F = polytope n := by
  obtain ⟨l, hF_eq⟩ := hF_exposed hF_nonempty
  have hx0_face : x0 ∈ l.toExposed (polytope n) := by
    simpa only [hF_eq, ContinuousLinearMap.toExposed] using hx0F
  have hx0_mem : x0 ∈ polytope n := hx0_face.1
  have hx0_max : ∀ y, y ∈ polytope n → l y ≤ l x0 := hx0_face.2
  -- Every feasible point differs from `x0` by a zero row-sum and zero column-sum direction.
  ext x
  constructor
  · intro hx
    exact hF_exposed.subset hx
  · intro hx
    let v : (Fin n × Fin n) → ℝ := x - x0
    rcases mem_polytope_iff.1 hx with ⟨hx_row, hx_col, -⟩
    rcases mem_polytope_iff.1 hx0_mem with ⟨hx0_row, hx0_col, -⟩
    have hv_row : ∀ r : Fin n, ∑ c : Fin n, v (r, c) = 0 := by
      intro r
      calc
        ∑ c : Fin n, v (r, c) = ∑ c : Fin n, x (r, c) - ∑ c : Fin n, x0 (r, c) := by
            simp [v, Finset.sum_sub_distrib]
        _ = 0 := by
            rw [hx_row r, hx0_row r]
            ring
    have hv_col : ∀ c : Fin n, ∑ r : Fin n, v (r, c) = 0 := by
      intro c
      calc
        ∑ r : Fin n, v (r, c) = ∑ r : Fin n, x (r, c) - ∑ r : Fin n, x0 (r, c) := by
            simp [v, Finset.sum_sub_distrib]
        _ = 0 := by
            rw [hx_col c, hx0_col c]
            ring
    obtain ⟨ε, hε_pos, hplus_mem, hminus_mem⟩ :=
      exists_pos_signed_perturbation_of_pos hn hx0_mem hx0_pos hv_row hv_col
    have hplus_le : l (x0 + ε • v) ≤ l x0 := hx0_max _ hplus_mem
    have hminus_le : l (x0 - ε • v) ≤ l x0 := hx0_max _ hminus_mem
    have hv_eval_zero : l v = 0 := by
      have hplus' : l x0 + ε * l v ≤ l x0 := by
        simpa [map_add, map_smul] using hplus_le
      have hminus' : l x0 - ε * l v ≤ l x0 := by
        simpa [sub_eq_add_neg, map_add, map_smul] using hminus_le
      have hplus'' : ε * l v ≤ 0 := by
        linarith
      have hminus'' : 0 ≤ ε * l v := by
        linarith
      have hεlv : ε * l v = 0 := le_antisymm hplus'' hminus''
      exact (mul_eq_zero.mp hεlv).resolve_left hε_pos.ne'
    have hx_eval : l x = l x0 := by
      calc
        l x = l (x0 + v) := by
          congr 1
          ext p
          simp [v]
        _ = l x0 + l v := by simp [map_add]
        _ = l x0 := by simp [hv_eval_zero]
    have hx_face : x ∈ l.toExposed (polytope n) := by
      refine ⟨hx, ?_⟩
      intro y hy
      calc
        l y ≤ l x0 := hx0_max y hy
        _ = l x := hx_eval.symm
    simpa only [hF_eq, ContinuousLinearMap.toExposed] using hx_face

/-- Every facet of the assignment polytope with `n ≥ 3` forces one
coordinate to vanish on the whole facet. -/
theorem exists_subset_coordinateZeroFace_of_isFacetOf
    {n : ℕ} (hn : 3 ≤ n) {F : Set ((Fin n × Fin n) → ℝ)}
    (hF : IsFacetOf (polytope n) F) :
    ∃ i j : Fin n, F ⊆ coordinateZeroFace n i j := by
  classical
  rcases hF with ⟨hF_nonempty, hF_exposed, hF_codim⟩
  obtain ⟨xF, hxF⟩ := hF_nonempty
  obtain ⟨l, hF_eq⟩ := hF_exposed ⟨xF, hxF⟩
  have hxF_face : xF ∈ l.toExposed (polytope n) := by
    simpa only [hF_eq, ContinuousLinearMap.toExposed] using hxF
  have hxF_mem : xF ∈ polytope n := hxF_face.1
  have hxF_max : ∀ y, y ∈ polytope n → l y ≤ l xF := hxF_face.2
  have hn_pos : 0 < n := by
    omega
  by_contra hnone
  push Not at hnone
  have hwitness :
      ∀ p : Fin n × Fin n, ∃ x : (Fin n × Fin n) → ℝ, x ∈ F ∧ 0 < x p := by
    intro p
    rcases not_subset.mp (hnone p.1 p.2) with ⟨x, hx, hxnot⟩
    have hx_mem : x ∈ polytope n := hF_exposed.subset hx
    rcases mem_polytope_iff.1 hx_mem with ⟨-, -, hnonneg⟩
    have hx_ne_zero : x p ≠ 0 := by
      intro hx_zero
      apply hxnot
      exact ⟨hx_mem, hx_zero⟩
    exact ⟨x, hx, lt_of_le_of_ne (hnonneg p.1 p.2) (Ne.symm hx_ne_zero)⟩
  choose x hx_mem_F hxpos using hwitness
  let N : ℝ := Fintype.card (Fin n × Fin n)
  let xsum : (Fin n × Fin n) → ℝ := ∑ p : Fin n × Fin n, x p
  let xbar : (Fin n × Fin n) → ℝ := (1 / N) • xsum
  have hN_nat_pos : 0 < Fintype.card (Fin n × Fin n) := by
    exact Fintype.card_pos_iff.mpr ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩)⟩
  have hN_pos : 0 < N := by
    dsimp [N]
    exact_mod_cast hN_nat_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hx_mem_poly : ∀ p : Fin n × Fin n, x p ∈ polytope n := by
    intro p
    exact hF_exposed.subset (hx_mem_F p)
  have hx_nonneg : ∀ p q : Fin n × Fin n, 0 ≤ x p q := by
    intro p q
    rcases mem_polytope_iff.1 (hx_mem_poly p) with ⟨-, -, hnonneg⟩
    exact hnonneg q.1 q.2
  have hxbar_mem : xbar ∈ polytope n := by
    rw [mem_polytope_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro r
      have hrow_each : ∀ p : Fin n × Fin n, ∑ c : Fin n, x p (r, c) = 1 := by
        intro p
        exact (mem_polytope_iff.1 (hx_mem_poly p)).1 r
      -- Averaging feasible points preserves the row equations.
      calc
        ∑ c : Fin n, xbar (r, c) = ∑ c : Fin n, (1 / N) * xsum (r, c) := by
            simp [xbar]
        _ = (1 / N) * ∑ c : Fin n, xsum (r, c) := by
            rw [Finset.mul_sum]
        _ = (1 / N) * ∑ c : Fin n, ∑ p : Fin n × Fin n, x p (r, c) := by
            congr 1
            simp [xsum]
        _ = (1 / N) * ∑ p : Fin n × Fin n, ∑ c : Fin n, x p (r, c) := by
            rw [Finset.sum_comm]
        _ = (1 / N) * ∑ p : Fin n × Fin n, (1 : ℝ) := by
            refine congrArg (fun t : ℝ ↦ (1 / N) * t) ?_
            refine Finset.sum_congr rfl ?_
            intro p hp
            exact hrow_each p
        _ = 1 := by
            calc
              (1 / N) * ∑ p : Fin n × Fin n, (1 : ℝ) = (1 / N) * N := by
                simp [N]
              _ = 1 := by
                field_simp [hN_ne]
    · intro c
      have hcol_each : ∀ p : Fin n × Fin n, ∑ r : Fin n, x p (r, c) = 1 := by
        intro p
        exact (mem_polytope_iff.1 (hx_mem_poly p)).2.1 c
      -- The same averaging argument preserves the column equations.
      calc
        ∑ r : Fin n, xbar (r, c) = ∑ r : Fin n, (1 / N) * xsum (r, c) := by
            simp [xbar]
        _ = (1 / N) * ∑ r : Fin n, xsum (r, c) := by
            rw [Finset.mul_sum]
        _ = (1 / N) * ∑ r : Fin n, ∑ p : Fin n × Fin n, x p (r, c) := by
            congr 1
            simp [xsum]
        _ = (1 / N) * ∑ p : Fin n × Fin n, ∑ r : Fin n, x p (r, c) := by
            rw [Finset.sum_comm]
        _ = (1 / N) * ∑ p : Fin n × Fin n, (1 : ℝ) := by
            refine congrArg (fun t : ℝ ↦ (1 / N) * t) ?_
            refine Finset.sum_congr rfl ?_
            intro p hp
            exact hcol_each p
        _ = 1 := by
            calc
              (1 / N) * ∑ p : Fin n × Fin n, (1 : ℝ) = (1 / N) * N := by
                simp [N]
              _ = 1 := by
                field_simp [hN_ne]
    · intro r c
      have hsum_nonneg : 0 ≤ xsum (r, c) := by
        simpa [xsum] using (Finset.sum_nonneg fun p hp ↦ hx_nonneg p (r, c))
      -- Coordinatewise nonnegativity is preserved by the positive average.
      simpa [xbar] using mul_nonneg (le_of_lt (one_div_pos.mpr hN_pos)) hsum_nonneg
  have hx_level : ∀ p : Fin n × Fin n, l (x p) = l xF := by
    intro p
    have hp_face : x p ∈ l.toExposed (polytope n) := by
      simpa only [hF_eq, ContinuousLinearMap.toExposed] using hx_mem_F p
    exact le_antisymm (hxF_max _ hp_face.1) (hp_face.2 xF hxF_mem)
  have hxbar_level : l xbar = l xF := by
    -- All witness points maximize the same exposing functional value, so their average does too.
    calc
      l xbar = (1 / N) * l xsum := by
        simp [xbar]
      _ = (1 / N) * ∑ p : Fin n × Fin n, l (x p) := by
            simp [xsum, map_sum]
      _ = (1 / N) * ∑ p : Fin n × Fin n, l xF := by
            refine congrArg (fun t : ℝ ↦ (1 / N) * t) ?_
            refine Finset.sum_congr rfl ?_
            intro p hp
            exact hx_level p
      _ = l xF := by
            calc
              (1 / N) * ∑ p : Fin n × Fin n, l xF = (1 / N) * (N * l xF) := by
                simp [N, Finset.mul_sum]
              _ = l xF := by
                field_simp [hN_ne]
  have hxbar_pos : ∀ q : Fin n × Fin n, 0 < xbar q := by
    intro q
    have hsingle_le : x q q ≤ xsum q := by
      simpa [xsum] using
        (Finset.single_le_sum (fun p hp ↦ hx_nonneg p q) (Finset.mem_univ q) :
          x q q ≤ ∑ p : Fin n × Fin n, x p q)
    have hsum_pos : 0 < xsum q := by
      exact lt_of_lt_of_le (hxpos q) hsingle_le
    -- The `q`th witness contributes strictly positively to the `q`th average coordinate.
    simpa [xbar] using mul_pos (one_div_pos.mpr hN_pos) hsum_pos
  have hxbar_face : xbar ∈ F := by
    have hxbar_exposed : xbar ∈ l.toExposed (polytope n) := by
      refine ⟨hxbar_mem, ?_⟩
      intro y hy
      calc
        l y ≤ l xF := hxF_max y hy
        _ = l xbar := hxbar_level.symm
    simpa only [hF_eq, ContinuousLinearMap.toExposed] using hxbar_exposed
  have hwhole :
      F = polytope n :=
    eq_polytope_of_isExposed_of_pos hn_pos hF_exposed ⟨xF, hxF⟩
      hxbar_face hxbar_pos
  rw [hwhole] at hF_codim
  omega

/-- A facet contained in a coordinate-zero face must coincide with that
coordinate face. -/
theorem eq_coordinateZeroFace_of_isFacetOf_of_subset
    {n : ℕ} (hn : 3 ≤ n) {F : Set ((Fin n × Fin n) → ℝ)}
    (hF : IsFacetOf (polytope n) F) {i j : Fin n}
    (hsubset : F ⊆ coordinateZeroFace n i j) :
    F = coordinateZeroFace n i j := by
  rcases hF with ⟨hF_nonempty, hF_exposed, hF_codim⟩
  have hG :
      IsFacetOf (polytope n) (coordinateZeroFace n i j) :=
    isFacetOf_coordinateZeroFace_of_three_le hn i j
  rcases hG with ⟨hG_nonempty, hG_exposed, hG_codim⟩
  obtain ⟨xF, hxF⟩ := hF_nonempty
  have hxFG : xF ∈ coordinateZeroFace n i j := hsubset hxF
  have hPdim :
      Module.finrank ℝ (affineSpan ℝ (polytope n)).direction =
        n * n - (2 * n - 1) := by
    simpa using finrank_direction_affineSpan_polytope n
  have hdim_eq :
      Module.finrank ℝ ↥((affineSpan ℝ F).direction) =
        Module.finrank ℝ ↥((affineSpan ℝ (coordinateZeroFace n i j)).direction) := by
    omega
  have h_aff_le :
      affineSpan ℝ F ≤ affineSpan ℝ (coordinateZeroFace n i j) := by
    exact affineSpan_mono ℝ hsubset
  have hdir_eq :
      (affineSpan ℝ F).direction =
        (affineSpan ℝ (coordinateZeroFace n i j)).direction := by
    exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le h_aff_le) hdim_eq
  have hspan_eq :
      affineSpan ℝ F = affineSpan ℝ (coordinateZeroFace n i j) := by
    -- Equal directions and a common point identify the two affine spans.
    refine (AffineSubspace.eq_iff_direction_eq_of_mem
      (subset_affineSpan ℝ _ hxF) (subset_affineSpan ℝ _ hxFG)).2 hdir_eq
  obtain ⟨l, hF_eq⟩ := hF_exposed ⟨xF, hxF⟩
  have hxF_face : xF ∈ l.toExposed (polytope n) := by
    simpa only [hF_eq, ContinuousLinearMap.toExposed] using hxF
  have hxF_mem : xF ∈ polytope n := hxF_face.1
  have hxF_max : ∀ y, y ∈ polytope n → l y ≤ l xF := hxF_face.2
  have hlevel : ∀ ⦃x : (Fin n × Fin n) → ℝ⦄, x ∈ F → l x = l xF := by
    intro x hx
    have hx_face : x ∈ l.toExposed (polytope n) := by
      simpa only [hF_eq, ContinuousLinearMap.toExposed] using hx
    exact le_antisymm (hxF_max x hx_face.1) (hx_face.2 xF hxF_mem)
  have hlevel_aff :
      ∀ ⦃x : (Fin n × Fin n) → ℝ⦄, x ∈ affineSpan ℝ F → l x = l xF := by
    intro x hx
    refine affineSpan_induction (k := ℝ) (s := F) (p := fun y : (Fin n × Fin n) → ℝ ↦
      l y = l xF) hx ?_ ?_
    · intro y hy
      exact hlevel hy
    · intro c u v w hu hv hw
      -- The exposing functional stays constant on the whole affine span of `F`.
      change l (c • (u - v) + w) = l xF
      calc
        l (c • (u - v) + w) = c * (l u - l v) + l w := by
            simp [map_add, map_sub]
        _ = l xF := by
            simp [hu, hv, hw]
  ext x
  constructor
  · intro hx
    exact hsubset hx
  · intro hx
    have hx_aff_face : x ∈ affineSpan ℝ F := by
      simpa [hspan_eq] using subset_affineSpan ℝ _ hx
    have hx_level : l x = l xF := hlevel_aff hx_aff_face
    have hx_exposed : x ∈ l.toExposed (polytope n) := by
      refine ⟨hx.1, ?_⟩
      intro y hy
      calc
        l y ≤ l xF := hxF_max y hy
        _ = l x := hx_level.symm
    simpa only [hF_eq, ContinuousLinearMap.toExposed] using hx_exposed

/-- When `n ≥ 3`, the facets of the assignment polytope are exactly the
coordinate faces cut out by the inequalities `x i j ≥ 0`. -/
theorem isFacetOf_polytope_iff_of_three_le
    {n : ℕ} (hn : 3 ≤ n) (F : Set ((Fin n × Fin n) → ℝ)) :
    IsFacetOf (polytope n) F ↔
      ∃ i j : Fin n, F = coordinateZeroFace n i j := by
  constructor
  · intro hF
    obtain ⟨i, j, hsubset⟩ := exists_subset_coordinateZeroFace_of_isFacetOf hn hF
    exact ⟨i, j, eq_coordinateZeroFace_of_isFacetOf_of_subset hn hF hsubset⟩
  · rintro ⟨i, j, rfl⟩
    -- The reverse implication is the coordinate-face facet theorem proved above.
    exact isFacetOf_coordinateZeroFace_of_three_le hn i j

end Assignment
