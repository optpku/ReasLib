/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Analysis.Convex.PolyhedralExtremeRay

/-!
# Projection cones of matrices

The projection cone of a real matrix `B` consists of the nonnegative row
multipliers `u` satisfying `uB = 0`. It is polyhedral and pointed. A finite
generating family can be pruned to extreme-ray generators, and a finite family
of generators representing every extreme ray generates the cone.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.15.
-/

public section

open scoped Matrix

namespace Matrix

/-- The projection cone of `B` consists of the nonnegative row multipliers annihilating `B`. -/
@[expose] def projectionCone {m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ) : Set (Fin m → ℝ) :=
  {u | 0 ≤ u ∧ u ᵥ* B = 0}

/-- Membership in the projection cone is pointwise nonnegativity and left annihilation of `B`. -/
theorem mem_projectionCone_iff {m p : ℕ} {B : Matrix (Fin m) (Fin p) ℝ} {u : Fin m → ℝ} :
    u ∈ B.projectionCone ↔ 0 ≤ u ∧ u ᵥ* B = 0 :=
  Iff.rfl

/-- The nonnegative row multipliers annihilating `B` form a cone containing zero. -/
@[expose] def projectionPointedCone {m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ) :
    PointedCone ℝ (Fin m → ℝ) where
  carrier := B.projectionCone
  zero_mem' := mem_projectionCone_iff.mpr ⟨le_rfl, Matrix.zero_vecMul B⟩
  add_mem' := by
    intro u v hu hv
    obtain ⟨hu_nonneg, hu_annihilates⟩ := mem_projectionCone_iff.mp hu
    obtain ⟨hv_nonneg, hv_annihilates⟩ := mem_projectionCone_iff.mp hv
    refine mem_projectionCone_iff.mpr ⟨fun i ↦ add_nonneg (hu_nonneg i) (hv_nonneg i), ?_⟩
    rw [Matrix.add_vecMul, hu_annihilates, hv_annihilates, add_zero]
  smul_mem' := by
    intro a u hu
    obtain ⟨hu_nonneg, hu_annihilates⟩ := mem_projectionCone_iff.mp hu
    change (a : ℝ) • u ∈ B.projectionCone
    refine mem_projectionCone_iff.mpr ⟨fun i ↦ mul_nonneg a.property (hu_nonneg i), ?_⟩
    rw [Matrix.smul_vecMul, hu_annihilates, smul_zero]

/-- The projection cone and its negative intersect only at zero. -/
theorem eq_zero_of_mem_projectionCone_of_neg_mem
    {m p : ℕ} {B : Matrix (Fin m) (Fin p) ℝ} {v : Fin m → ℝ}
    (hv : v ∈ B.projectionCone) (hnegv : -v ∈ B.projectionCone) : v = 0 := by
  obtain ⟨hv_nonneg, _⟩ := mem_projectionCone_iff.mp hv
  obtain ⟨hnegv_nonneg, _⟩ := mem_projectionCone_iff.mp hnegv
  ext i
  exact le_antisymm (neg_nonneg.mp (hnegv_nonneg i)) (hv_nonneg i)

private lemma neg_single_one_dotProduct {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    (fun j ↦ -Pi.single i (1 : ℝ) j) ⬝ᵥ u = -u i := by
  change (-(Pi.single i (1 : ℝ))) ⬝ᵥ u = -u i
  rw [neg_dotProduct, single_one_dotProduct]

/-- The projection cone is polyhedral. Its annihilation equalities are imposed by the
opposite row blocks `Bᵀ` and `-Bᵀ`, and its nonnegativity inequalities by negative
coordinate rows. -/
theorem projectionCone_isPolyhedral {m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ) :
    is_polyhedral_cone B.projectionCone := by
  let coordRows : Fin m → Fin m → ℝ := fun i ↦ -Pi.single i (1 : ℝ)
  let tailRows : Fin (p + m) → Fin m → ℝ := Fin.append (-Bᵀ) coordRows
  let M : Matrix (Fin (p + (p + m))) (Fin m) ℝ := Fin.append Bᵀ tailRows
  refine is_polyhedral_cone_iff.mpr ⟨p + (p + m), M, ?_⟩
  ext u
  have hpos (j : Fin p) : (M *ᵥ u) (Fin.castAdd (p + m) j) = (u ᵥ* B) j := by
    rw [← mulVec_transpose]
    change M (Fin.castAdd (p + m) j) ⬝ᵥ u = Bᵀ j ⬝ᵥ u
    exact congrArg (fun row ↦ row ⬝ᵥ u) (Fin.append_left Bᵀ tailRows j)
  have hneg (j : Fin p) : (M *ᵥ u) (Fin.natAdd p (Fin.castAdd m j)) = -((u ᵥ* B) j) := by
    calc
      _ = ((-Bᵀ) *ᵥ u) j := by
        change M (Fin.natAdd p (Fin.castAdd m j)) ⬝ᵥ u = (-Bᵀ) j ⬝ᵥ u
        exact congrArg (fun row ↦ row ⬝ᵥ u)
          ((Fin.append_right Bᵀ tailRows (Fin.castAdd m j)).trans
            (Fin.append_left (-Bᵀ) coordRows j))
      _ = _ := by rw [neg_mulVec, mulVec_transpose, Pi.neg_apply]
  have hcoord (i : Fin m) : (M *ᵥ u) (Fin.natAdd p (Fin.natAdd p i)) = -u i := by
    calc
      _ = (fun j ↦ -Pi.single i (1 : ℝ) j) ⬝ᵥ u := by
        change M (Fin.natAdd p (Fin.natAdd p i)) ⬝ᵥ u = (-Pi.single i (1 : ℝ)) ⬝ᵥ u
        exact congrArg (fun row ↦ row ⬝ᵥ u)
          ((Fin.append_right Bᵀ tailRows (Fin.natAdd p i)).trans
            (Fin.append_right (-Bᵀ) coordRows i))
      _ = _ := neg_single_one_dotProduct u i
  change u ∈ B.projectionCone ↔ M *ᵥ u ≤ 0
  rw [mem_projectionCone_iff]
  constructor
  · rintro ⟨hu, huB⟩ s
    change (M *ᵥ u) s ≤ 0
    cases s using Fin.addCases with
    | left j => simp only [hpos, huB, Pi.zero_apply, le_refl]
    | right s =>
        cases s using Fin.addCases with
        | left j => simp only [hneg, huB, Pi.zero_apply, neg_zero, le_refl]
        | right i =>
            rw [hcoord]
            exact neg_nonpos.mpr (hu i)
  · intro hu
    refine ⟨fun i ↦ neg_nonpos.mp ?_, ?_⟩
    · rw [← hcoord i]
      exact hu (Fin.natAdd p (Fin.natAdd p i))
    · funext j
      have hj := hu (Fin.castAdd (p + m) j)
      have hj' := hu (Fin.natAdd p (Fin.castAdd m j))
      rw [hpos] at hj
      rw [hneg] at hj'
      exact le_antisymm hj (neg_nonpos.mp hj')

/-- The projection cone is pointed because its vectors are pointwise nonnegative. -/
theorem projectionCone_isPointed {m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ) :
    is_pointed ℝ B.projectionCone := by
  apply is_pointed_iff_eq_zero_of_mem_linealitySpace.mpr
  intro v hv
  have hzero : (0 : Fin m → ℝ) ∈ B.projectionCone := B.projectionPointedCone.zero_mem
  have htranslate := mem_linealitySpace_iff.mp hv hzero
  exact eq_zero_of_mem_projectionCone_of_neg_mem
    (by simpa using htranslate 1) (by simpa using htranslate (-1))

/-- A nonextreme generator of the projection cone belongs to the cone generated by the
remaining vectors of the given finite family. -/
theorem nonextremeGenerator_mem_deletedCone {m p q : ℕ} (B : Matrix (Fin m) (Fin p) ℝ)
    (rays : Fin (q + 1) → Fin m → ℝ) (i : Fin (q + 1))
    (h_cone : B.projectionCone = Conic.finitelyGeneratedCone (R := ℝ) rays)
    (hi_not_extreme : ¬ IsExtremeRayOfCone B.projectionCone (rays i)) :
    rays i ∈ Conic.finitelyGeneratedCone (R := ℝ) (fun j : Fin q ↦ rays (i.succAbove j)) :=
  nonextremeGenerator_mem_deletedCone_of_pointed B.projectionCone rays i
    B.projectionCone_isPointed h_cone hi_not_extreme

/-- A finite generating family for the projection cone can be pruned to a finite family
consisting entirely of extreme-ray generators. -/
theorem exists_extremeRayGenerators_of_finiteFamily {m p q : ℕ}
    (B : Matrix (Fin m) (Fin p) ℝ) (rays : Fin q → Fin m → ℝ)
    (h_cone : B.projectionCone = Conic.finitelyGeneratedCone (R := ℝ) rays) :
    ∃ k : ℕ, ∃ gen : Fin k → Fin m → ℝ,
      B.projectionCone = Conic.finitelyGeneratedCone (R := ℝ) gen ∧
        ∀ s : Fin k, IsExtremeRayOfCone B.projectionCone (gen s) :=
  existsExtremeRayGeneratingFamilyOfPointedFiniteCone B.projectionCone
    B.projectionCone_isPointed rays h_cone

/-- A pointed projection cone has a finite generating family consisting entirely of
extreme-ray generators. -/
theorem exists_extremeRayGenerators_of_pointed {m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ)
    (h_pointed : is_pointed ℝ B.projectionCone) :
    ∃ k : ℕ, ∃ gen : Fin k → Fin m → ℝ,
      B.projectionCone = Conic.finitelyGeneratedCone (R := ℝ) gen ∧
        ∀ s : Fin k, IsExtremeRayOfCone B.projectionCone (gen s) :=
  existsExtremeRayGeneratingFamilyOfPointedPolyhedralCone B.projectionCone
    B.projectionCone_isPolyhedral h_pointed

/-- A pointed projection cone is generated by any finite family of its extreme-ray generators
that represents every extreme ray up to `SameRay ℝ`. -/
theorem projectionCone_eq_finitelyGeneratedCone_of_extremeRays {m p q : ℕ}
    (B : Matrix (Fin m) (Fin p) ℝ) (rays : Fin q → Fin m → ℝ)
    (h_pointed : is_pointed ℝ B.projectionCone)
    (h_rays_extreme : ∀ t : Fin q, IsExtremeRayOfCone B.projectionCone (rays t))
    (h_extreme_rep : ∀ r : Fin m → ℝ, IsExtremeRayOfCone B.projectionCone r →
      ∃ t : Fin q, SameRay ℝ r (rays t)) :
    B.projectionCone = Conic.finitelyGeneratedCone (R := ℝ) rays := by
  obtain ⟨k, gen, hgen, hgen_extreme⟩ := B.exists_extremeRayGenerators_of_pointed h_pointed
  apply Set.Subset.antisymm
  · rw [hgen]
    apply Conic.cone_min
    rintro _ ⟨s, rfl⟩
    exact (hgen_extreme s).mem_finitelyGeneratedCone_of_representatives
      rays h_rays_extreme h_extreme_rep
  · change PointedCone.hull ℝ (Set.range rays) ≤ B.projectionPointedCone
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact (h_rays_extreme t).mem

end Matrix
