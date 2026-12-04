module

/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Analysis.Convex.ProjectionCone
public import ReasLib.Geometry.Convex.Conic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import ReasLib.Analysis.Convex.FinitelyGeneratedCone.Closed
import ReasLib.Analysis.Convex.MinkowskiWeyl
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped BigOperators Matrix Pointwise

/-- The homogeneous inequality matrix for the projection cone of `B`, with rows
from `Bᵀ`, its negative, and the negative coordinate vectors in that order. -/
@[expose] def Matrix.projectionConePresentationMatrix
    {r m : ℕ}
    (B : Matrix (Fin r) (Fin m) ℚ) :
    Matrix (Fin (m + (m + r))) (Fin r) ℚ :=
  fun i ↦
    Fin.addCases
      B.transpose
      (Fin.addCases (-B.transpose) fun j : Fin r ↦ -Pi.single j (1 : ℚ))
      i

/-- Casting the rational row `-Pi.single i 1` gives the corresponding real row. -/
private lemma projectionConeCastNonnegRow
    {r : ℕ}
    (i : Fin r) :
    (fun j ↦ ((-(Pi.single i (1 : ℚ) : Fin r → ℚ)) j : ℝ)) =
      (fun j ↦ -((Pi.single i (1 : ℝ) : Fin r → ℝ) j)) := by
  -- Normalize the casted rational singleton row coordinatewise.
  ext j
  by_cases h : j = i
  · subst h
    simp [Pi.single]
  · simp [Pi.single, h]

/-- The nonnegativity row `-Pi.single i 1` evaluates to `-u i`. -/
private lemma projectionConeNonnegRow_dot
    {r : ℕ}
    (u : Fin r → ℝ)
    (i : Fin r) :
    (fun j ↦ -((Pi.single i (1 : ℝ) : Fin r → ℝ) j)) ⬝ᵥ u = -u i := by
  change (-(Pi.single i (1 : ℝ))) ⬝ᵥ u = -u i
  rw [neg_dotProduct, single_one_dotProduct]

/-- The projection cone of a rational matrix is exactly one explicit
rational homogeneous inequality system. -/
lemma Matrix.projectionCone_eq_primal_feasible_region
    {r m : ℕ}
    (B : Matrix (Fin r) (Fin m) ℚ) :
    Matrix.projectionCone (B.map (Rat.castHom ℝ)) =
      primal_feasible_region ((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) 0 := by
  ext u
  rw [Matrix.mem_projectionCone_iff, mem_primal_feasible_region_iff]
  constructor
  · rintro ⟨hu_nonneg, huB⟩
    intro s
    cases s using Fin.addCases with
    | left j =>
        have hj :
            ((((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) *ᵥ u)
                (Fin.castAdd (m + r) j)) =
              ((((B.transpose).map (Rat.castHom ℝ)) *ᵥ u) j) := by
          simp [Matrix.projectionConePresentationMatrix, Matrix.mulVec, Fin.addCases_left]
        rw [hj]
        have hzero : ((((B.transpose).map (Rat.castHom ℝ)) *ᵥ u) j) = 0 := by
          simpa [Matrix.transpose_map, Matrix.mulVec_transpose] using congrFun huB j
        rw [hzero]
        simp
    | right s =>
        cases s using Fin.addCases with
        | left j =>
            have hj :
                ((((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) *ᵥ u)
                    (Fin.natAdd m (Fin.castAdd r j))) =
                  (((-((B.transpose).map (Rat.castHom ℝ))) *ᵥ u) j) := by
              simp [Matrix.projectionConePresentationMatrix, Matrix.mulVec, Fin.addCases_right,
                Fin.addCases_left]
            rw [hj]
            have hzero : (((-((B.transpose).map (Rat.castHom ℝ))) *ᵥ u) j) = 0 := by
              simpa [Matrix.transpose_map, Matrix.neg_mulVec, Matrix.mulVec_transpose] using
                congrArg Neg.neg (congrFun huB j)
            rw [hzero]
            simp
        | right i =>
            have hi :
                ((((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) *ᵥ u)
                    (Fin.natAdd m (Fin.natAdd m i))) =
                  -u i := by
              calc
                ((((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) *ᵥ u)
                    (Fin.natAdd m (Fin.natAdd m i)))
                    =
                      (fun j ↦ ((-(Pi.single i (1 : ℚ) : Fin r → ℚ)) j : ℝ)) ⬝ᵥ u := by
                        simp [Matrix.projectionConePresentationMatrix, Matrix.mulVec, Fin.addCases_right]
                _ = (fun j ↦ -((Pi.single i (1 : ℝ) : Fin r → ℝ) j)) ⬝ᵥ u := by
                      rw [projectionConeCastNonnegRow i]
                _ = -u i := projectionConeNonnegRow_dot u i
            rw [hi]
            exact neg_nonpos.mpr (hu_nonneg i)
  · intro hu
    refine ⟨?_, ?_⟩
    · intro i
      have hi_nonpos :
          ((((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) *ᵥ u)
              (Fin.natAdd m (Fin.natAdd m i))) ≤ 0 :=
        hu (Fin.natAdd m (Fin.natAdd m i))
      have hi :
          ((((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) *ᵥ u)
              (Fin.natAdd m (Fin.natAdd m i))) =
            -u i := by
        calc
          ((((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) *ᵥ u)
              (Fin.natAdd m (Fin.natAdd m i)))
              =
                (fun j ↦ ((-(Pi.single i (1 : ℚ) : Fin r → ℚ)) j : ℝ)) ⬝ᵥ u := by
                  simp [Matrix.projectionConePresentationMatrix, Matrix.mulVec, Fin.addCases_right]
          _ = (fun j ↦ -((Pi.single i (1 : ℝ) : Fin r → ℝ) j)) ⬝ᵥ u := by
                rw [projectionConeCastNonnegRow i]
          _ = -u i := projectionConeNonnegRow_dot u i
      rw [hi] at hi_nonpos
      exact neg_nonpos.mp hi_nonpos
    · ext j
      have hj_nonpos :
          ((((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) *ᵥ u)
              (Fin.castAdd (m + r) j)) ≤ 0 :=
        hu (Fin.castAdd (m + r) j)
      have hj_neg_nonpos :
          ((((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) *ᵥ u)
              (Fin.natAdd m (Fin.castAdd r j))) ≤ 0 :=
        hu (Fin.natAdd m (Fin.castAdd r j))
      have hj₁ : ((u ᵥ* (B.map (Rat.castHom ℝ))) j) ≤ 0 := by
        have hcol : ((((B.transpose).map (Rat.castHom ℝ)) *ᵥ u) j) ≤ 0 := by
          simpa [Matrix.projectionConePresentationMatrix, Matrix.mulVec, Fin.addCases_left] using
            hj_nonpos
        simpa [Matrix.transpose_map, Matrix.mulVec_transpose] using hcol
      have hj₂ : 0 ≤ ((u ᵥ* (B.map (Rat.castHom ℝ))) j) := by
        have hnegcol :
            (((-((B.transpose).map (Rat.castHom ℝ))) *ᵥ u) j) ≤ 0 := by
          simpa [Matrix.projectionConePresentationMatrix, Matrix.mulVec, Fin.addCases_right,
            Fin.addCases_left] using hj_neg_nonpos
        have hnegcol' : -((((B.transpose).map (Rat.castHom ℝ)) *ᵥ u) j) ≤ 0 := by
          simpa [Matrix.neg_mulVec] using hnegcol
        have hcol : 0 ≤ ((((B.transpose).map (Rat.castHom ℝ)) *ᵥ u) j) := by
          exact neg_nonpos.mp hnegcol'
        simpa [Matrix.transpose_map, Matrix.mulVec_transpose] using hcol
      exact le_antisymm hj₁ hj₂

/-- Every extreme point of the projection cone of a rational matrix is zero. -/
private theorem extremePoint_eq_zero_of_memPolyhedronProjectionCone
    {r m : ℕ}
    {B : Matrix (Fin r) (Fin m) ℚ}
    {u : Fin r → ℝ}
    (hu : u ∈ (Matrix.projectionCone (B.map (Rat.castHom ℝ))).extremePoints ℝ) :
    u = 0 := by
  let C := Matrix.projectionCone (B.map (Rat.castHom ℝ))
  have hu_ext := mem_extremePoints_iff_left.mp hu
  have hu_mem : u ∈ C := hu_ext.1
  by_cases huzero : u = 0
  · exact huzero
  have hhalf_mem : ((1 / 2 : ℝ) • u) ∈ C :=
    PointedCone.smul_mem (B.map (Rat.castHom ℝ)).projectionPointedCone (by positivity) hu_mem
  have hthreeHalf_mem : ((3 / 2 : ℝ) • u) ∈ C :=
    PointedCone.smul_mem (B.map (Rat.castHom ℝ)).projectionPointedCone (by positivity) hu_mem
  have hu_open : u ∈ openSegment ℝ ((1 / 2 : ℝ) • u) ((3 / 2 : ℝ) • u) := by
    rw [mem_openSegment_iff_div]
    refine ⟨(1 : ℝ), (1 : ℝ), by positivity, by positivity, ?_⟩
    ext i
    simp [Pi.smul_apply]
    ring
  have hleft : ((1 / 2 : ℝ) • u) = u :=
    hu_ext.2 ((1 / 2 : ℝ) • u) hhalf_mem ((3 / 2 : ℝ) • u) hthreeHalf_mem hu_open
  have hsmul_zero : (((1 / 2 : ℝ) - 1) • u) = 0 := by
    simpa [sub_smul] using sub_eq_zero.mpr hleft
  rcases smul_eq_zero.mp hsmul_zero with hcoeff | huzero'
  · norm_num at hcoeff
  · exact huzero'

/-- The projection cone attached to a rational auxiliary matrix admits a
finite generating family with rational coordinates. -/
lemma Matrix.exists_rational_projection_cone_generators
    {r m : ℕ}
    (B : Matrix (Fin r) (Fin m) ℚ) :
    ∃ t : ℕ, ∃ U : Matrix (Fin r) (Fin t) ℚ,
      Matrix.projectionCone (B.map (Rat.castHom ℝ)) =
        closure (Conic.finitelyGeneratedCone (R := ℝ) (fun j : Fin t ↦ fun i : Fin r ↦ (U i j : ℝ))) := by
  have hpoly :
      Matrix.projectionCone (B.map (Rat.castHom ℝ)) =
        primal_feasible_region ((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) 0 :=
    Matrix.projectionCone_eq_primal_feasible_region B
  rcases exists_rational_matrix_cone_of_rational_matrix_polyhedral_cone
      (Matrix.projectionConePresentationMatrix B) with ⟨t, U, hU⟩
  have hcone :
      Matrix.projectionCone (B.map (Rat.castHom ℝ)) =
        (matrix_cone (U.map (Rat.castHom ℝ)) : Set (Fin r → ℝ)) := by
    calc
      Matrix.projectionCone (B.map (Rat.castHom ℝ)) =
          primal_feasible_region ((Matrix.projectionConePresentationMatrix B).map (Rat.castHom ℝ)) 0 := hpoly
      _ = (matrix_cone (U.map (Rat.castHom ℝ)) : Set (Fin r → ℝ)) := hU
  have hcolumns :
      Conic.finitelyGeneratedCone (R := ℝ) (fun j : Fin t ↦ fun i : Fin r ↦ (U i j : ℝ)) =
        (matrix_cone (U.map (Rat.castHom ℝ)) : Set (Fin r → ℝ)) :=
    Matrix.coe_columnCone_eq_hull_range (fun j : Fin t ↦ fun i : Fin r ↦ (U i j : ℝ))
  have hclosed :
      IsClosed (Conic.finitelyGeneratedCone (R := ℝ)
        (fun j : Fin t ↦ fun i : Fin r ↦ (U i j : ℝ))) := by
    rw [hcolumns]
    exact Matrix.isClosed_columnCone (fun j : Fin t ↦ fun i : Fin r ↦ (U i j : ℝ))
  refine ⟨t, U, ?_⟩
  rw [hclosed.closure_eq, hcolumns]
  exact hcone
