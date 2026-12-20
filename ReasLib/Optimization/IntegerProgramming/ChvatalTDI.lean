/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ChvatalClosure
public import ReasLib.Optimization.IntegerProgramming.TotalDualIntegrality
import all ReasLib.Optimization.LinearProgramming
import ReasLib.Optimization.LinearProgramming.Duality
import Mathlib.Data.Rat.Floor

/-! Coordinatewise floor rounding of totally dual integral systems with integral matrices. -/

open scoped BigOperators Matrix

namespace ChvatalClosure

public section

variable {m n : ℕ}

/-- Selecting a single row of an integral constraint matrix gives a Chvátal multiplier
when all coordinates are designated integer. -/
private theorem single_row_isChvatalMultiplier
    (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) :
    IsChvatalMultiplier
      (A.map (Int.castRingHom ℝ))
      Finset.univ
      (Pi.single i (1 : ℝ)) := by
  -- Unfold the pure-integer multiplier conditions and check the selected row directly.
  rw [isChvatalMultiplier_univ_iff]
  refine ⟨?_, ?_⟩
  · intro k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  · intro j
    refine ⟨A i j, ?_⟩
    rw [Matrix.single_one_vecMul]
    rfl

/-- For an integral constraint matrix and an integral objective, a primal feasible point
and a dual feasible point imply that the rational primal program attains its maximum. -/
private theorem rational_primal_finite_of_dual_witness
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℚ)
    (c : Fin n → ℤ)
    {x : Fin n → ℝ}
    {u : Fin m → ℝ}
    (hx : x ∈ primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)))
    (hu : u ∈ LinearProgramming.rational_dual_feasible_region (A.map (Int.castRingHom ℚ)) c) :
    LinearProgramming.rational_primal_has_finite_optimum (A.map (Int.castRingHom ℚ)) b c := by
  let AReal : Matrix (Fin m) (Fin n) ℝ := (A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)
  let bReal : Fin m → ℝ := fun i ↦ (b i : ℝ)
  let cReal : Fin n → ℝ := fun j ↦ (c j : ℝ)
  have hxPrimal : x ∈ primal_feasible_region AReal bReal := by
    -- Repackage the matrix polyhedron membership as primal feasibility.
    simpa [AReal, bReal, Function.comp_def] using hx
  have huDual : u ∈ dual_feasible_region AReal cReal := by
    -- The rational dual owner is definitionally the same dual system after casting to `ℝ`.
    rcases (LinearProgramming.mem_rational_dual_feasible_region_iff.mp hu) with ⟨huRow, huNonneg⟩
    rw [mem_dual_feasible_region_iff]
    refine ⟨?_, huNonneg⟩
    simpa [AReal, cReal] using huRow
  rcases linear_programming_duality_primal_optimum_exists
      AReal bReal cReal ⟨x, hxPrimal⟩ ⟨u, huDual⟩ with
    ⟨xStar, hxStar, hxGreatest⟩
  rw [LinearProgramming.rational_primal_has_finite_optimum_iff]
  refine ⟨xStar, ?_, ?_⟩
  · -- Transport the primal optimizer back to the rational owner.
    simpa [AReal, bReal, primal_feasible_region, rational_matrix_polyhedron] using hxStar
  · -- The objective-value set is the same set after unfolding the rational owner.
    simpa [AReal, bReal, cReal, primal_objective_values, primal_feasible_region,
      rational_matrix_polyhedron] using hxGreatest

/-- A nonnegative integer weighted sum of rational floors is at most the floor of the
corresponding weighted sum. -/
private theorem int_dotProduct_floor_le_floor_dotProduct
    (z : Fin m → ℤ)
    (hzNonneg : ∀ i, 0 ≤ z i)
    (b : Fin m → ℚ) :
    ((∑ i, z i * Int.floor (b i) : ℤ) : ℝ) ≤
      (((Int.floor ((fun i ↦ (z i : ℝ)) ⬝ᵥ fun i ↦ (b i : ℝ))) : ℤ) : ℝ) := by
  have hsumLe :
      (((∑ i, z i * Int.floor (b i) : ℤ) : ℝ)) ≤
        (fun i ↦ (z i : ℝ)) ⬝ᵥ fun i ↦ (b i : ℝ) := by
    -- Compare the integer floor sum termwise with the original weighted sum.
    calc
      (((∑ i, z i * Int.floor (b i) : ℤ) : ℝ))
          = ∑ i, (((z i * Int.floor (b i) : ℤ) : ℝ)) := by
              simp
      _ = ∑ i, ((z i : ℝ) * ((Int.floor (b i) : ℤ) : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            simp [Int.cast_mul]
      _ ≤ ∑ i, ((z i : ℝ) * (b i : ℝ)) := by
            refine Finset.sum_le_sum ?_
            intro i _
            exact mul_le_mul_of_nonneg_left
              (show (((Int.floor (b i) : ℤ) : ℝ) ≤ (b i : ℝ)) by
                simpa only [Rat.floor_cast] using Int.floor_le (b i : ℝ))
              (show (0 : ℝ) ≤ (z i : ℝ) by exact_mod_cast hzNonneg i)
      _ = (fun i ↦ (z i : ℝ)) ⬝ᵥ fun i ↦ (b i : ℝ) := by
            rfl
  have hsInt :
      (∑ i, z i * Int.floor (b i) : ℤ) ≤
        Int.floor ((fun i ↦ (z i : ℝ)) ⬝ᵥ fun i ↦ (b i : ℝ)) := by
    -- Once the left-hand side is known to lie below the real sum, `Int.le_floor` closes it.
    exact Int.le_floor.mpr hsumLe
  exact_mod_cast hsInt

/-- For a totally dual integral system with an integral matrix and rational right-hand
side, every point feasible for the floor-rounded system belongs to the pure-integer
Chvátal closure. -/
private theorem floor_feasible_subset_of_tdi
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℚ)
    (hTDI : LinearProgramming.totally_dual_integral (A.map (Int.castRingHom ℚ)) b)
    {x : Fin n → ℝ}
    (hx : x ∈ primal_feasible_region
      (A.map (Int.castRingHom ℝ))
      (fun i ↦ (Int.floor (b i) : ℝ))) :
    x ∈ chvatalClosure (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) Finset.univ := by
  classical
  let AReal : Matrix (Fin m) (Fin n) ℝ := A.map (Int.castRingHom ℝ)
  let AQ : Matrix (Fin m) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
  let bReal : Fin m → ℝ := fun i ↦ (b i : ℝ)
  let floorB : Fin m → ℝ := fun i ↦ (Int.floor (b i) : ℝ)
  have hfloorLe : ∀ i, floorB i ≤ bReal i := by
    intro i
    dsimp [floorB, bReal]
    simpa only [Rat.floor_cast] using Int.floor_le (b i : ℝ)
  have hxFloor : AReal *ᵥ x ≤ floorB := by
    simpa [AReal, floorB, mem_primal_feasible_region_iff] using hx
  have hxBase : x ∈ primal_feasible_region AReal bReal := by
    -- The floor-rounded system is a subsystem of the original one.
    rw [mem_primal_feasible_region_iff]
    intro i
    exact (hxFloor i).trans (hfloorLe i)
  rw [chvatalClosure.mem_iff]
  refine ⟨hxBase, ?_⟩
  intro u hu
  let c : Fin n → ℤ := fun j ↦ Classical.choose (hu.exists_int (Finset.mem_univ j))
  have hcEq : (fun j ↦ (c j : ℝ)) = u ᵥ* AReal := by
    -- Record the integral objective induced by the Chvátal multiplier once.
    funext j
    exact (Classical.choose_spec (hu.exists_int (Finset.mem_univ j))).symm
  have huRat : u ∈ LinearProgramming.rational_dual_feasible_region AQ c := by
    -- The multiplier is a feasible dual point for the induced integral objective.
    rw [LinearProgramming.mem_rational_dual_feasible_region_iff]
    refine ⟨?_, fun i ↦ hu.nonneg i⟩
    simpa [AQ, AReal, c, Function.comp_def] using hcEq.symm
  have hFinite : LinearProgramming.rational_primal_has_finite_optimum AQ b c :=
    rational_primal_finite_of_dual_witness A b c hxBase huRat
  have hDual := hTDI c hFinite
  rw [LinearProgramming.rational_dual_has_integral_optimal_solution_iff] at hDual
  rcases hDual with ⟨yStar, hyStar, hyInt, hyLeast⟩
  rcases (LinearProgramming.mem_rational_dual_feasible_region_iff.mp hyStar) with ⟨hyRow, hyNonneg⟩
  rcases (mem_integerVectors_iff.mp hyInt) with ⟨z, hzCast⟩
  have hzEq : yStar = Int.cast ∘ z := hzCast
  have hzNonneg : ∀ i, 0 ≤ z i := by
    -- Integrality plus nonnegativity upgrades the dual optimum to an `ℤ`-valued nonnegative row.
    intro i
    have hyi : 0 ≤ yStar i := hyNonneg i
    have hzVal : yStar i = (z i : ℝ) := by
      simp [hzEq]
    rw [hzVal] at hyi
    exact_mod_cast hyi
  have hyRowEq : yStar ᵥ* AReal = u ᵥ* AReal := by
    -- Both dual points realize the same integral objective `c`.
    calc
      yStar ᵥ* AReal = (fun j ↦ (c j : ℝ)) := by
        simpa [AQ, AReal, c, Function.comp_def] using hyRow
      _ = u ᵥ* AReal := hcEq
  have hyFloorLe :
      yStar ⬝ᵥ floorB ≤
        (((Int.floor (yStar ⬝ᵥ bReal) : ℤ) : ℝ)) := by
    -- Bound the floored right-hand side by the floor of the dual optimum value.
    have hyFloorEq :
        yStar ⬝ᵥ floorB = ((∑ i, z i * Int.floor (b i) : ℤ) : ℝ) := by
      calc
        yStar ⬝ᵥ floorB = ∑ i, yStar i * floorB i := rfl
        _ = ∑ i, ((z i : ℝ) * floorB i) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              simp [floorB, hzEq]
        _ = ∑ i, (((z i * Int.floor (b i) : ℤ) : ℝ)) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              simp [floorB, Int.cast_mul]
        _ = ((∑ i, z i * Int.floor (b i) : ℤ) : ℝ) := by
              simp
    have hyDotEq :
        (fun i ↦ (z i : ℝ)) ⬝ᵥ (fun i ↦ (b i : ℝ)) = yStar ⬝ᵥ bReal := by
      calc
        (fun i ↦ (z i : ℝ)) ⬝ᵥ (fun i ↦ (b i : ℝ))
            = ∑ i, (z i : ℝ) * (b i : ℝ) := rfl
        _ = ∑ i, yStar i * bReal i := by
              refine Finset.sum_congr rfl ?_
              intro i _
              simp [bReal, hzEq]
        _ = yStar ⬝ᵥ bReal := rfl
    calc
      yStar ⬝ᵥ floorB = ((∑ i, z i * Int.floor (b i) : ℤ) : ℝ) := hyFloorEq
      _ ≤ (((Int.floor ((fun i ↦ (z i : ℝ)) ⬝ᵥ fun i ↦ (b i : ℝ))) : ℤ) : ℝ) :=
        int_dotProduct_floor_le_floor_dotProduct z hzNonneg b
      _ = (((Int.floor (yStar ⬝ᵥ bReal) : ℤ) : ℝ)) := by rw [hyDotEq]
  have hyOptLe : yStar ⬝ᵥ bReal ≤ u ⬝ᵥ bReal := by
    -- The integral dual optimum is least among all feasible dual points, including `u`.
    exact hyLeast.2 ⟨u, huRat, rfl⟩
  have hyFloorOptLe :
      (((Int.floor (yStar ⬝ᵥ bReal) : ℤ) : ℝ)) ≤
        (((Int.floor (u ⬝ᵥ bReal) : ℤ) : ℝ)) := by
    exact_mod_cast Int.floor_le_floor hyOptLe
  -- Compare against the integral optimal dual solution and then transfer back to `u`.
  calc
    (u ᵥ* AReal) ⬝ᵥ x = (yStar ᵥ* AReal) ⬝ᵥ x := by rw [hyRowEq]
    _ = yStar ⬝ᵥ (AReal *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
    _ ≤ yStar ⬝ᵥ floorB := dotProduct_le_dotProduct_of_nonneg_left hxFloor hyNonneg
    _ ≤ (((Int.floor (yStar ⬝ᵥ bReal) : ℤ) : ℝ)) := hyFloorLe
    _ ≤ (((Int.floor (u ⬝ᵥ bReal) : ℤ) : ℝ)) := hyFloorOptLe

/-- For a totally dual integral system with an integral matrix and rational right-hand
side, the pure-integer Chvátal closure is the real feasible region obtained by
rounding the right-hand side down coordinatewise. -/
theorem eq_floor_polyhedron_of_tdi
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℚ)
    (hTDI : LinearProgramming.totally_dual_integral (A.map (Int.castRingHom ℚ)) b) :
    chvatalClosure (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) Finset.univ =
      primal_feasible_region
        (A.map (Int.castRingHom ℝ))
        (fun i ↦ (Int.floor (b i) : ℝ)) := by
  ext x
  constructor
  · intro hx
    rw [chvatalClosure.mem_iff] at hx
    rw [mem_primal_feasible_region_iff]
    intro i
    have hRowCut := hx.2 (Pi.single i (1 : ℝ)) (single_row_isChvatalMultiplier A i)
    -- The unit row multiplier recovers exactly the floored `i`th row inequality.
    change (A.map (Int.castRingHom ℝ)).row i ⬝ᵥ x ≤ (Int.floor (b i) : ℝ)
    simpa only [Matrix.single_one_vecMul, single_one_dotProduct, Rat.floor_cast] using hRowCut
  · intro hx
    exact floor_feasible_subset_of_tdi A b hTDI hx

/-- The pure-integer Chvátal closure of a totally dual integral system with an integral
matrix and rational right-hand side equals the rational matrix polyhedron with the same
matrix and the coordinatewise floor of the right-hand side. -/
theorem eq_floor_rational_polyhedron_of_tdi
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℚ)
    (hTDI : LinearProgramming.totally_dual_integral (A.map (Int.castRingHom ℚ)) b) :
    chvatalClosure (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) Finset.univ =
      rational_matrix_polyhedron
        (A.map (Int.castRingHom ℚ))
        (fun i ↦ (Int.floor (b i) : ℚ)) := by
  simpa [rational_matrix_polyhedron, Function.comp_def] using
    eq_floor_polyhedron_of_tdi A b hTDI

/-- For a totally dual integral system with an integral matrix and rational right-hand
side, a real vector belongs to the pure-integer Chvátal closure exactly when it
satisfies the floor-rounded system. -/
theorem mem_iff_mulVec_le_floor_of_tdi
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℚ)
    (hTDI : LinearProgramming.totally_dual_integral (A.map (Int.castRingHom ℚ)) b)
    (x : Fin n → ℝ) :
    x ∈ chvatalClosure (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) Finset.univ ↔
      (A.map (Int.castRingHom ℝ)) *ᵥ x ≤ fun i ↦ (Int.floor (b i) : ℝ) := by
  rw [eq_floor_polyhedron_of_tdi A b hTDI, mem_primal_feasible_region_iff]

end

end ChvatalClosure
