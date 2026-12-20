/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import ReasLib.Optimization.FeasibleRegion
public import ReasLib.Optimization.Constraints.MixedSupportingHyperplane
import Mathlib.Algebra.BigOperators.Fin
import ReasLib.Optimization.MixedInteger.Flattening
import ReasLib.Optimization.IntegerProgramming.SqrtTwoStrip
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for mixed-integer hulls

An irrational matrix coefficient can give a mixed-integer hull that fails to
be polyhedral. Even with rational matrices, an irrational right-hand side
can force an irrational singleton, which has no rational polyhedral
description.

A rational triangle gives a separate counterexample. Every rational supporting
line meets the mixed-integer lattice, while the mixed-integer hull is confined
to the base of the triangle.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 4.8 and 4.12.
-/

public section

open scoped Matrix

/-- A real matrix has rational entries when each coefficient is the real coercion of some
rational number. -/
@[expose] def Matrix.HasRationalEntries {ι κ : Type*}
    (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j, ∃ q : ℚ, A i j = (q : ℝ)

/-- A real vector has rational entries when each coordinate is the real coercion of some rational
number. -/
@[expose] def HasRationalCoordinates {ι : Type*}
    (b : ι → ℝ) : Prop :=
  ∀ i, ∃ q : ℚ, b i = (q : ℝ)

/-- The mixed point of `ℝ^0 × ℝ^1` whose unique real coordinate is
`√2`. -/
private noncomputable def sqrtTwoMixedPoint : MixedRealPoint 0 1 :=
  (fun i ↦ Fin.elim0 i, ![Real.sqrt 2])

/-- The singleton `{sqrtTwoMixedPoint}` is not a rational mixed
polyhedron. -/
private lemma sqrtTwoMixedPoint_not_rationalMixedPolyhedron :
    ¬ is_rational_mixed_polyhedron ({sqrtTwoMixedPoint} : Set (MixedRealPoint 0 1)) := by
  let x : Fin 1 → ℝ := ![Real.sqrt 2]
  intro hRational
  have hFlat :
      (Fin.appendEquiv 0 1 '' ({sqrtTwoMixedPoint} : Set (MixedRealPoint 0 1))) =
        ({x} : Set (Fin 1 → ℝ)) := by
    -- Flattening the singleton keeps only its unique real coordinate.
    ext u
    simp [sqrtTwoMixedPoint, x, Fin.appendEquiv]
  have hFlatRational : is_rational_polyhedron ({x} : Set (Fin 1 → ℝ)) := by
    -- Rewrite the mixed singleton through its flattened `Fin 1` presentation.
    simpa [is_rational_mixed_polyhedron, hFlat] using hRational
  rcases hFlatRational with ⟨m, A, b, hAb⟩
  change {x} = primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) at hAb
  have hx_mem : x ∈ primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) := by
    rw [← hAb]
    simp
  have hx_row :
      ∀ i : Fin m, (A i 0 : ℝ) * Real.sqrt 2 ≤ b i := by
    intro i
    have hxi := hx_mem i
    simpa [x, rational_matrix_polyhedron, Matrix.mulVec, dotProduct] using hxi
  let posRows : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < A i 0
  have hpos_nonempty : posRows.Nonempty := by
    by_contra hpos_empty
    have hA_nonpos : ∀ i : Fin m, (A i 0 : ℝ) ≤ 0 := by
      intro i
      have hi_not_pos : ¬ 0 < A i 0 := by
        intro hi_pos
        exact hpos_empty ⟨i, Finset.mem_filter.2 ⟨by simp, hi_pos⟩⟩
      exact_mod_cast le_of_not_gt hi_not_pos
    let xPlus : Fin 1 → ℝ := ![Real.sqrt 2 + 1]
    have hxPlus_mem : xPlus ∈ primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) := by
      intro i
      have hi := hx_row i
      have hAi_nonpos := hA_nonpos i
      simpa [xPlus, rational_matrix_polyhedron, Matrix.mulVec, dotProduct] using
        (by linarith : (A i 0 : ℝ) * (Real.sqrt 2 + 1) ≤ b i)
    rw [← hAb] at hxPlus_mem
    have hxPlus_eq : xPlus = x := Set.mem_singleton_iff.1 hxPlus_mem
    have hcoord := congrFun hxPlus_eq 0
    norm_num [xPlus, x] at hcoord
  have hactive_pos : ∃ i : Fin m, 0 < A i 0 ∧ (A i 0 : ℝ) * Real.sqrt 2 = b i := by
    by_contra hactive
    let δ : Fin m → ℝ := fun i ↦ ((b i : ℝ) - (A i 0 : ℝ) * Real.sqrt 2) / (A i 0 : ℝ)
    let ε : ℝ := (posRows.inf' hpos_nonempty δ) / 2
    have hδ_pos : ∀ i ∈ posRows, 0 < δ i := by
      intro i hi
      have hi_pos : 0 < A i 0 := (Finset.mem_filter.1 hi).2
      have hi_le := hx_row i
      have hi_ne :
          (A i 0 : ℝ) * Real.sqrt 2 ≠ b i := by
        intro hi_eq
        exact hactive ⟨i, hi_pos, hi_eq⟩
      have hi_lt : (A i 0 : ℝ) * Real.sqrt 2 < b i :=
        lt_of_le_of_ne hi_le hi_ne
      have hnum_pos : 0 < (b i : ℝ) - (A i 0 : ℝ) * Real.sqrt 2 := by
        linarith
      have hden_pos : 0 < (A i 0 : ℝ) := by
        exact_mod_cast hi_pos
      dsimp [δ]
      exact div_pos hnum_pos hden_pos
    have hε_pos : 0 < ε := by
      have hInf_pos : 0 < posRows.inf' hpos_nonempty δ := by
        refine (Finset.lt_inf'_iff _).2 ?_
        intro i hi
        exact hδ_pos i hi
      dsimp [ε]
      exact half_pos hInf_pos
    let xPlus : Fin 1 → ℝ := ![Real.sqrt 2 + ε]
    have hxPlus_mem : xPlus ∈ primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) := by
      intro i
      by_cases hi_pos : 0 < A i 0
      · have hi_mem : i ∈ posRows := Finset.mem_filter.2 ⟨by simp, hi_pos⟩
        have hε_le : ε ≤ δ i := by
          dsimp [ε]
          exact
            (half_le_self
              (show 0 ≤ posRows.inf' hpos_nonempty δ from
                le_of_lt ((Finset.lt_inf'_iff _).2 hδ_pos))).trans
              (Finset.inf'_le _ hi_mem)
        have hAi_pos : 0 < (A i 0 : ℝ) := by
          exact_mod_cast hi_pos
        have hi_bound : (A i 0 : ℝ) * ε ≤ (b i : ℝ) - (A i 0 : ℝ) * Real.sqrt 2 := by
          have hδ_eq :
              (A i 0 : ℝ) * δ i = (b i : ℝ) - (A i 0 : ℝ) * Real.sqrt 2 := by
            dsimp [δ]
            field_simp [ne_of_gt hAi_pos]
          have hmul : (A i 0 : ℝ) * ε ≤ (A i 0 : ℝ) * δ i := by
            exact mul_le_mul_of_nonneg_left hε_le hAi_pos.le
          rwa [hδ_eq] at hmul
        simpa [xPlus, rational_matrix_polyhedron, Matrix.mulVec, dotProduct, add_mul] using
          (by linarith [hx_row i, hi_bound] :
            (A i 0 : ℝ) * (Real.sqrt 2 + ε) ≤ b i)
      · have hAi_nonpos : (A i 0 : ℝ) ≤ 0 := by
          exact_mod_cast le_of_not_gt hi_pos
        simpa [xPlus, rational_matrix_polyhedron, Matrix.mulVec, dotProduct, add_mul] using
          (by nlinarith [hx_row i] : (A i 0 : ℝ) * (Real.sqrt 2 + ε) ≤ b i)
    rw [← hAb] at hxPlus_mem
    have hxPlus_eq : xPlus = x := Set.mem_singleton_iff.1 hxPlus_mem
    have hcoord := congrFun hxPlus_eq 0
    have : Real.sqrt 2 + ε = Real.sqrt 2 := by simpa [xPlus, x] using hcoord
    linarith
  rcases hactive_pos with ⟨i, hi_pos, hi_eq⟩
  have hAi_ne : (A i 0 : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast hi_pos)
  have hdiv : Real.sqrt 2 = (b i : ℝ) / (A i 0 : ℝ) := by
    refine (eq_div_iff hAi_ne).2 ?_
    simpa [mul_comm] using hi_eq
  have hx0 : Real.sqrt 2 = ((b i / A i 0 : ℚ) : ℝ) := by
    simpa using hdiv
  exact irrational_sqrt_two.ne_rat (b i / A i 0) hx0

/-- If the mixed-system matrices are allowed to have nonrational entries, the
convex hull of the mixed-integer feasible set need not be a polyhedron. -/
theorem exists_nonrational_matrix_nonpolyhedral_mixed_integer_hull :
    ∃ m n p : ℕ,
      ∃ A : Matrix (Fin m) (Fin n) ℝ,
        ∃ G : Matrix (Fin m) (Fin p) ℝ,
          ∃ b : Fin m → ℝ,
            (¬ Matrix.HasRationalEntries A ∨ ¬ Matrix.HasRationalEntries G) ∧
              ¬ is_mixed_polyhedron
                (convexHull ℝ (mixed_integer_points (real_mixed_polyhedron A G b))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-Real.sqrt 2, 1; 0, -1]
  let G : Matrix (Fin 2) (Fin 0) ℝ := 0
  let b : Fin 2 → ℝ := ![0, -1]
  refine ⟨2, 2, 0, A, G, b, ?_⟩
  constructor
  · left
    intro hA_rational
    -- The top-left entry is `-√2`, so a rational presentation would force `√2` to be rational.
    rcases hA_rational 0 0 with ⟨q, hq⟩
    have hentry : (-Real.sqrt 2 : ℝ) = q := by
      simpa [A] using hq
    have hsqrt : Real.sqrt 2 = (-q : ℝ) := by
      linarith
    exact irrational_sqrt_two.ne_rat (-q) (by simpa using hsqrt)
  · intro hHullPolyhedron
    have hFlatPoints :
        Fin.appendEquiv 2 0 '' mixed_integer_points (real_mixed_polyhedron A G b) =
          (LinearEquiv.finTwoArrow ℝ ℝ).symm '' exercise_4_30_real_feasible_set := by
      ext z
      constructor
      · rintro ⟨xy, hxy, rfl⟩
        rcases xy with ⟨x, y⟩
        rcases (mem_mixed_integer_points_iff).1 hxy with ⟨hxP, hxInt⟩
        rw [mem_mixed_integer_lattice_iff, mem_integerVectors_iff] at hxInt
        rcases hxInt with ⟨xInt, rfl⟩
        rw [mem_real_mixed_polyhedron_iff] at hxP
        have hupper : ((xInt 1 : ℤ) : ℝ) ≤ Real.sqrt 2 * (xInt 0 : ℝ) := by
          have hrow0 : -Real.sqrt 2 * (xInt 0 : ℝ) + (xInt 1 : ℝ) ≤ 0 := by
            simpa [A, G, b, Matrix.mulVec, dotProduct] using hxP 0
          linarith
        have hone : 1 ≤ xInt 1 := by
          have hrow1 : -((xInt 1 : ℤ) : ℝ) ≤ -1 := by
            simpa [A, G, b, Matrix.mulVec, dotProduct] using hxP 1
          exact_mod_cast (by linarith : (1 : ℝ) ≤ (xInt 1 : ℝ))
        refine ⟨exercise_4_30_real_point (xInt 0, xInt 1), ?_, ?_⟩
        · -- The two defining rows are exactly the strip feasibility inequalities.
          exact Set.mem_image_of_mem exercise_4_30_real_point ⟨hone, hupper⟩
        · ext i
          fin_cases i
          · rfl
          · rfl
      · rintro ⟨u, hu, rfl⟩
        rcases hu with ⟨xInt, hxInt, rfl⟩
        refine ⟨((LinearEquiv.finTwoArrow ℝ ℝ).symm (exercise_4_30_real_point xInt),
            fun i ↦ Fin.elim0 i), ?_, ?_⟩
        · refine (mem_mixed_integer_points_iff).2 ?_
          constructor
          · rw [mem_real_mixed_polyhedron_iff]
            intro i
            fin_cases i
            · -- The first row is `x₂ ≤ √2 x₁`.
              simpa [A, G, b, exercise_4_30_real_point, Matrix.mulVec, dotProduct, mul_comm]
                using hxInt.2
            · -- The second row is `1 ≤ x₂`.
              have hrow1 : -(xInt.2 : ℝ) ≤ -1 := by
                have hrow1' : (1 : ℝ) ≤ (xInt.2 : ℝ) := by
                  exact_mod_cast hxInt.1
                linarith
              simpa [A, G, b, exercise_4_30_real_point, Matrix.mulVec, dotProduct]
                using hrow1
          · rw [mem_mixed_integer_lattice_iff, mem_integerVectors_iff]
            refine ⟨![xInt.1, xInt.2], ?_⟩
            ext i
            fin_cases i <;> simp [exercise_4_30_real_point]
        · ext i
          fin_cases i <;> simp [exercise_4_30_real_point, Fin.appendEquiv]
    have hFlatHull :
        (Fin.appendEquiv 2 0 '' convexHull ℝ (mixed_integer_points (real_mixed_polyhedron A G b))) =
          (LinearEquiv.finTwoArrow ℝ ℝ).symm '' convexHull ℝ exercise_4_30_real_feasible_set := by
      calc
        Fin.appendEquiv 2 0 '' convexHull ℝ (mixed_integer_points (real_mixed_polyhedron A G b))
            = convexHull ℝ
                (Fin.appendEquiv 2 0 '' mixed_integer_points (real_mixed_polyhedron A G b)) := by
                  rw [appendEquiv_image_convexHull]
        _ =
            convexHull ℝ
              ((LinearEquiv.finTwoArrow ℝ ℝ).symm '' exercise_4_30_real_feasible_set) := by
              rw [hFlatPoints]
        _ = (LinearEquiv.finTwoArrow ℝ ℝ).symm '' convexHull ℝ exercise_4_30_real_feasible_set := by
              symm
              exact (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap.image_convexHull
                exercise_4_30_real_feasible_set
    -- Transport the strip hull through the flattening equivalence with an empty second block.
    exact exercise_4_30_convexHull_real_feasible_set_not_polyhedron <| by
      simpa [is_mixed_polyhedron, hFlatHull] using hHullPolyhedron

/-- Even with rational matrices `A` and `G`, a nonrational right-hand side can
yield a mixed-integer hull that is not a rational polyhedron. -/
theorem exists_nonrational_rhs_nonrational_mixed_integer_hull :
    ∃ m n p : ℕ,
      ∃ A : Matrix (Fin m) (Fin n) ℚ,
        ∃ G : Matrix (Fin m) (Fin p) ℚ,
          ∃ b : Fin m → ℝ,
            ¬ HasRationalCoordinates b ∧
              ¬ is_rational_mixed_polyhedron
                (convexHull ℝ
                  (mixed_integer_points
                    (rationalMatrixMixedPolyhedron A G b))) := by
  let A : Matrix (Fin 2) (Fin 0) ℚ := 0
  let G : Matrix (Fin 2) (Fin 1) ℚ := !![(1 : ℚ); -1]
  let b : Fin 2 → ℝ := ![Real.sqrt 2, -Real.sqrt 2]
  refine ⟨2, 0, 1, A, G, b, ?_⟩
  constructor
  · intro hb_rational
    rcases hb_rational 0 with ⟨q, hq⟩
    exact irrational_sqrt_two.ne_rat q (by simpa [b] using hq)
  · have hPolyhedronSingleton :
        rationalMatrixMixedPolyhedron A G b = {sqrtTwoMixedPoint} := by
        ext xy
        constructor
        · intro hxy
          rw [mem_rationalMatrixMixedPolyhedron_iff] at hxy
          rcases xy with ⟨x, y⟩
          have hupper : y 0 ≤ Real.sqrt 2 := by
            simpa [A, G, b, Matrix.mulVec, dotProduct] using hxy 0
          have hlower : Real.sqrt 2 ≤ y 0 := by
            have hrow1 : -(y 0) ≤ -Real.sqrt 2 := by
              simpa [A, G, b, Matrix.mulVec, dotProduct] using hxy 1
            linarith
          have hy : y = ![Real.sqrt 2] := by
            ext i
            fin_cases i
            exact le_antisymm hupper hlower
          have hx : x = fun i ↦ Fin.elim0 i := by
            ext i
            exact Fin.elim0 i
          rw [Set.mem_singleton_iff]
          simp [sqrtTwoMixedPoint, hx, hy]
        · rintro rfl
          -- The two rational rows cut out the single coordinate equation `y = √2`.
          rw [mem_rationalMatrixMixedPolyhedron_iff]
          intro i
          fin_cases i <;> simp [A, G, b, sqrtTwoMixedPoint, Matrix.mulVec, dotProduct]
    have hMixedIntegerSingleton :
        mixed_integer_points (rationalMatrixMixedPolyhedron A G b) =
          {sqrtTwoMixedPoint} := by
      ext xy
      rw [mem_mixed_integer_points_iff, hPolyhedronSingleton]
      constructor
      · intro hxy
        exact hxy.1
      · intro hxy
        constructor
        · exact hxy
        · rcases Set.mem_singleton_iff.1 hxy with rfl
          rw [mem_mixed_integer_lattice_iff, mem_integerVectors_iff]
          refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
          ext i
          exact Fin.elim0 i
    have hHullSingleton :
        convexHull ℝ
            (mixed_integer_points (rationalMatrixMixedPolyhedron A G b)) =
          {sqrtTwoMixedPoint} := by
      -- Once the feasible set is already a singleton, taking mixed-integer points and convex hull
      -- does not change it.
      rw [hMixedIntegerSingleton, convexHull_singleton]
    simpa [hHullSingleton] using sqrtTwoMixedPoint_not_rationalMixedPolyhedron

namespace MixedIntegerHull

open MixedRealPoint

/-- The `x`-coefficients of the explicit triangle system. -/
private def counterexampleA : Matrix (Fin 3) (Fin 1) ℚ := fun i _ ↦ ![-2, 2, 0] i

/-- The `y`-coefficients of the explicit triangle system. -/
private def counterexampleG : Matrix (Fin 3) (Fin 1) ℚ := fun i _ ↦ ![1, 1, -1] i

/-- The right-hand side of the explicit triangle system. -/
private def counterexampleb : Fin 3 → ℚ := ![0, 2, 0]

/-- The rational triangle with vertices `(0,0)`, `(1,0)`, and `(1/2,1)`. -/
private def counterexamplePolyhedron : Set (MixedRealPoint 1 1) :=
  rational_mixed_polyhedron counterexampleA counterexampleG counterexampleb

/-- Scalar coordinates packaged as a point of `ℝ × ℝ`. -/
private def point (x y : ℝ) : MixedRealPoint 1 1 :=
  (fun _ ↦ x, fun _ ↦ y)

/-- The horizontal slice cut out by the equation `y = 0`. -/
private def zeroHeightSlice : Set (MixedRealPoint 1 1) :=
  {xy | xy.2 0 = 0}

/-- On `Fin 1`, the mixed linear objective with rational
coefficients has one `x`-term and one `y`-term. -/
private lemma mixed_linear_objective_rat_fin_one
    (c d : Fin 1 → ℚ) (xy : MixedRealPoint 1 1) :
    mixed_linear_objective (fun i ↦ (c i : ℝ)) (fun j ↦ (d j : ℝ)) xy =
      (c 0 : ℝ) * xy.1 0 + (d 0 : ℝ) * xy.2 0 := by
  -- Collapse both finite sums to their unique coordinate.
  simp [mixed_linear_objective_def, dotProduct, Fin.sum_univ_one]

/-- Membership in the explicit polyhedron is equivalent to the three
scalar inequalities defining the triangle. -/
private lemma mem_counterexample_polyhedron_iff (xy : MixedRealPoint 1 1) :
    xy ∈ counterexamplePolyhedron ↔
      0 ≤ xy.2 0 ∧ xy.2 0 ≤ 2 * xy.1 0 ∧ xy.2 0 ≤ 2 - 2 * xy.1 0 := by
  rw [counterexamplePolyhedron, mem_rational_mixed_polyhedron_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    -- Read the third row as `0 ≤ y`.
    have hy_nonneg : 0 ≤ xy.2 0 := by
      have h2' : -(xy.2 0) ≤ 0 := by
        simpa [counterexampleA,
          counterexampleG, counterexampleb, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h2
      linarith
    -- Rearrange the first row into the inequality `y ≤ 2x`.
    have hy_le_left : xy.2 0 ≤ 2 * xy.1 0 := by
      norm_num [counterexampleA,
        counterexampleG, counterexampleb, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0 ⊢
      linarith
    -- Rearrange the second row into the inequality `y ≤ 2 - 2x`.
    have hy_le_right : xy.2 0 ≤ 2 - 2 * xy.1 0 := by
      norm_num [counterexampleA,
        counterexampleG, counterexampleb, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h1 ⊢
      linarith
    exact ⟨hy_nonneg, hy_le_left, hy_le_right⟩
  · rintro ⟨hy_nonneg, hy_le_left, hy_le_right⟩ i
    -- Check the three rows of the matrix inequality one at a time.
    fin_cases i
    · norm_num [counterexampleA,
        counterexampleG, counterexampleb, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      linarith
    · norm_num [counterexampleA,
        counterexampleG, counterexampleb, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      linarith
    · norm_num [counterexampleA,
        counterexampleG, counterexampleb, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      linarith

/-- Every point of the explicit triangle has `x`-coordinate in
the interval `[0,1]`. -/
private lemma counterexample_x_bounds {xy : MixedRealPoint 1 1}
    (hxy : xy ∈ counterexamplePolyhedron) :
    0 ≤ xy.1 0 ∧ xy.1 0 ≤ 1 := by
  -- Combine the two upper bounds on `y` with the lower bound `0 ≤ y`.
  rcases (mem_counterexample_polyhedron_iff xy).1 hxy with ⟨hy_nonneg, hy_le_left, hy_le_right⟩
  constructor <;> linarith

/-- The left base vertex belongs to the explicit triangle. -/
private lemma point_zero_mem_counterexample_polyhedron :
    point 0 0 ∈ counterexamplePolyhedron := by
  -- The origin satisfies each defining inequality.
  rw [mem_counterexample_polyhedron_iff]
  norm_num [point]

/-- The right base vertex belongs to the explicit triangle. -/
private lemma point_one_mem_counterexample_polyhedron :
    point 1 0 ∈ counterexamplePolyhedron := by
  -- The point `(1,0)` lies on the bottom edge of the triangle.
  rw [mem_counterexample_polyhedron_iff]
  norm_num [point]

/-- The top vertex `(1/2, 1)` belongs to the explicit triangle. -/
private lemma point_top_mem_counterexample_polyhedron :
    point (1 / 2 : ℝ) 1 ∈ counterexamplePolyhedron := by
  -- The top vertex satisfies the two slanted inequalities at equality.
  rw [mem_counterexample_polyhedron_iff]
  norm_num [point]

/-- Points with `x = 0` lie in the mixed-integer lattice. -/
private lemma point_zero_mem_mixed_integer_lattice (y : ℝ) :
    point 0 y ∈ mixed_integer_lattice 1 1 := by
  -- Witness the integral first coordinate by the constant integer vector `0`.
  refine mem_mixed_integer_lattice_exists_iff.mpr ⟨fun _ ↦ (0 : ℤ), ?_⟩
  funext i
  norm_num [point, Function.comp_apply]

/-- Points with `x = 1` lie in the mixed-integer lattice. -/
private lemma point_one_mem_mixed_integer_lattice (y : ℝ) :
    point 1 y ∈ mixed_integer_lattice 1 1 := by
  -- Witness the integral first coordinate by the constant integer vector `1`.
  refine mem_mixed_integer_lattice_exists_iff.mpr ⟨fun _ ↦ (1 : ℤ), ?_⟩
  funext i
  norm_num [point, Function.comp_apply]

/-- If a supporting hyperplane is vertical, then it contains one of the
integer base vertices `(0,0)` or `(1,0)`. -/
private lemma vertical_supporting_hyperplane_hits_integer_x
    {c d : Fin 1 → ℚ} {δ : ℚ}
    (hNonzero : c ≠ 0 ∨ d ≠ 0)
    (hValid : IsValidRationalInequality counterexamplePolyhedron c d δ)
    (hFace : (counterexamplePolyhedron ∩ rationalHyperplane c d δ).Nonempty)
    (hd0 : d 0 = 0) :
    point 0 0 ∈ rationalHyperplane c d δ ∨
      point 1 0 ∈ rationalHyperplane c d δ := by
  have hd : d = 0 := by
    ext j
    fin_cases j
    exact hd0
  have hc : c ≠ 0 := by
    rcases hNonzero with hc | hd_ne
    · exact hc
    · exfalso
      exact hd_ne hd
  have hc0 : c 0 ≠ 0 := by
    intro hc0_eq
    apply hc
    ext i
    fin_cases i
    exact hc0_eq
  rcases hFace with ⟨xy, hxyFace⟩
  have hxy_mem : xy ∈ counterexamplePolyhedron := hxyFace.1
  have hxy_hyperplane : xy ∈ rationalHyperplane c d δ := hxyFace.2
  have hxy_bounds := counterexample_x_bounds hxy_mem
  have hx_nonneg := hxy_bounds.1
  have hx_le_one := hxy_bounds.2
  -- Reduce the face equation to a scalar equality `c x = δ`.
  have hxy_eq : (c 0 : ℝ) * xy.1 0 = (δ : ℝ) := by
    rw [mem_rationalHyperplane_iff,
      mixed_linear_objective_rat_fin_one] at hxy_hyperplane
    simpa [hd0] using hxy_hyperplane
  -- Evaluate the valid inequality on the two integer base vertices.
  have hPointZeroValid : 0 ≤ (δ : ℝ) := by
    have hPointZero := isValidRationalInequality_iff.mp hValid point_zero_mem_counterexample_polyhedron
    rw [mixed_linear_objective_rat_fin_one] at hPointZero
    simpa [point, hd0] using hPointZero
  have hPointOneValid : (c 0 : ℝ) ≤ (δ : ℝ) := by
    have hPointOne := isValidRationalInequality_iff.mp hValid point_one_mem_counterexample_polyhedron
    rw [mixed_linear_objective_rat_fin_one] at hPointOne
    simpa [point, hd0] using hPointOne
  have hc0R : (c 0 : ℝ) ≠ 0 := by
    exact_mod_cast hc0
  have hc0_sign : (c 0 : ℝ) < 0 ∨ 0 < (c 0 : ℝ) := by
    exact lt_or_gt_of_ne hc0R
  rcases hc0_sign with hc0_neg | hc0_pos
  · left
    -- A negative `x`-coefficient forces the supporting line to be `x = 0`.
    have hδ_nonpos : (δ : ℝ) ≤ 0 := by
      rw [← hxy_eq]
      exact mul_nonpos_of_nonpos_of_nonneg hc0_neg.le hx_nonneg
    have hδ_zero : (0 : ℝ) = (δ : ℝ) := by
      linarith
    rw [mem_rationalHyperplane_iff, mixed_linear_objective_rat_fin_one]
    simpa [point, hd0] using hδ_zero
  · right
    -- A positive `x`-coefficient forces the supporting line to be `x = 1`.
    have hδ_le : (δ : ℝ) ≤ (c 0 : ℝ) := by
      rw [← hxy_eq]
      simpa using mul_le_mul_of_nonneg_left hx_le_one hc0_pos.le
    have hδ_eq : (c 0 : ℝ) = (δ : ℝ) := by
      linarith
    rw [mem_rationalHyperplane_iff, mixed_linear_objective_rat_fin_one]
    simpa [point, hd0] using hδ_eq

/-- Every mixed-integer point of the triangle lies on the base edge
`y = 0`. -/
private lemma mixed_integer_points_subset_zero_height_slice :
    mixed_integer_points counterexamplePolyhedron ⊆ zeroHeightSlice := by
  intro xy hxy
  rcases (mem_mixed_integer_points_iff).1 hxy with ⟨hxy_mem, hxy_lattice⟩
  rcases (mem_counterexample_polyhedron_iff xy).1 hxy_mem with ⟨hy_nonneg, hy_le_left, hy_le_right⟩
  rcases counterexample_x_bounds hxy_mem with ⟨hx_nonneg, hx_le_one⟩
  rcases mem_mixed_integer_lattice_exists_iff.mp hxy_lattice with ⟨z, hz⟩
  -- Convert the integral representation of the `x`-coordinate into scalar bounds on `z 0`.
  have hx_cast : xy.1 0 = (z 0 : ℝ) := by
    exact congrFun hz 0
  have hz_nonneg_real : (0 : ℝ) ≤ (z 0 : ℝ) := by
    simpa [hx_cast] using hx_nonneg
  have hz_le_one_real : (z 0 : ℝ) ≤ 1 := by
    simpa [hx_cast] using hx_le_one
  have hz_nonneg : (0 : ℤ) ≤ z 0 := by
    exact_mod_cast hz_nonneg_real
  have hz_le_one : z 0 ≤ 1 := by
    exact_mod_cast hz_le_one_real
  have hz_cases : z 0 = 0 ∨ z 0 = 1 := by
    omega
  change xy.2 0 = 0
  rcases hz_cases with hz_zero | hz_one
  · -- When `x = 0`, the inequality `y ≤ 2x` forces `y = 0`.
    have hx_zero : xy.1 0 = 0 := by
      simpa [hz_zero] using hx_cast
    linarith
  · -- When `x = 1`, the inequality `y ≤ 2 - 2x` forces `y = 0`.
    have hx_one : xy.1 0 = 1 := by
      simpa [hz_one] using hx_cast
    linarith

/-- The slice `y = 0` is convex. -/
private lemma zero_height_slice_convex : Convex ℝ zeroHeightSlice := by
  intro a ha b hb u v hu hv huv
  -- The second coordinate of a convex combination is the same convex combination of heights.
  have ha0 : a.2 0 = 0 := by
    simpa [zeroHeightSlice] using ha
  have hb0 : b.2 0 = 0 := by
    simpa [zeroHeightSlice] using hb
  change u * a.2 0 + v * b.2 0 = 0
  simp [ha0, hb0]

/-- The convex hull of the mixed-integer points stays on the base
edge `y = 0`. -/
private lemma convexHull_mixed_integer_points_subset_zero_height_slice :
    convexHull ℝ (mixed_integer_points counterexamplePolyhedron) ⊆ zeroHeightSlice := by
  -- The zero-height slice is convex and already contains every mixed-integer point.
  apply convexHull_min
  · exact mixed_integer_points_subset_zero_height_slice
  · exact zero_height_slice_convex

/-- There exists a rational polyhedron `P = {(x, y) ∈ ℝ^n × ℝ^p | A x + G y ≤ b}`
for which every rational supporting hyperplane of `P` contains a point of `ℤ^n × ℝ^p`, but
`P` is not the convex hull of its mixed-integer points. -/
theorem exists_supporting_hyperplane_counterexample :
    ∃ m n p : ℕ,
      ∃ A : Matrix (Fin m) (Fin n) ℚ,
      ∃ G : Matrix (Fin m) (Fin p) ℚ,
      ∃ b : Fin m → ℚ,
        let P := rational_mixed_polyhedron A G b
        let S := mixed_integer_points P
        (∀ H : Set (MixedRealPoint n p),
            IsRationalSupportingHyperplane P H →
              ∃ z : MixedRealPoint n p,
                z ∈ H ∧ z ∈ mixed_integer_lattice n p) ∧
          P ≠ convexHull ℝ S := by
  refine ⟨3, 1, 1, counterexampleA, counterexampleG, counterexampleb, ?_⟩
  change
    (∀ H : Set (MixedRealPoint 1 1),
        IsRationalSupportingHyperplane counterexamplePolyhedron H →
          ∃ z : MixedRealPoint 1 1,
            z ∈ H ∧ z ∈ mixed_integer_lattice 1 1) ∧
      counterexamplePolyhedron ≠ convexHull ℝ (mixed_integer_points counterexamplePolyhedron)
  constructor
  · intro H hH
    rcases isRationalSupportingHyperplane_iff.mp hH with ⟨c, d, δ, hNonzero, hValid, hFace, hH⟩
    by_cases hd0 : d 0 = 0
    · -- In the vertical case, the supporting line must be one of the integer side lines.
      have hVertical := vertical_supporting_hyperplane_hits_integer_x hNonzero hValid hFace hd0
      rw [← hH] at hVertical
      rcases hVertical with hZero | hOne
      · refine ⟨point 0 0, hZero, point_zero_mem_mixed_integer_lattice 0⟩
      · refine ⟨point 1 0, hOne, point_one_mem_mixed_integer_lattice 0⟩
    · -- In the nonvertical case, solve the hyperplane equation at the integer coordinate `x = 0`.
      refine ⟨point 0 ((δ : ℝ) / (d 0 : ℝ)), ?_, point_zero_mem_mixed_integer_lattice _⟩
      rw [hH, mem_rationalHyperplane_iff, mixed_linear_objective_rat_fin_one]
      have hd0R : (d 0 : ℝ) ≠ 0 := by
        exact_mod_cast hd0
      simpa [point] using mul_div_cancel₀ (δ : ℝ) hd0R
  · intro hEq
    -- The top vertex belongs to `P`, so equality would force it into the mixed-integer hull.
    have hTopInHull :
        point (1 / 2 : ℝ) 1 ∈ convexHull ℝ (mixed_integer_points counterexamplePolyhedron) := by
      rw [← hEq]
      exact point_top_mem_counterexample_polyhedron
    -- But every point of that hull lies on the base edge `y = 0`.
    have hTopOnBase : point (1 / 2 : ℝ) 1 ∈ zeroHeightSlice := by
      exact convexHull_mixed_integer_points_subset_zero_height_slice hTopInHull
    dsimp [zeroHeightSlice, point] at hTopOnBase
    norm_num at hTopOnBase

end MixedIntegerHull
