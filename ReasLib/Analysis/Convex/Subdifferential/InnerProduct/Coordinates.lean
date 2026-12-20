/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Analysis.Convex.EuclideanSubdifferential

/-!
# Subdifferentials in Euclidean coordinates

Precomposing a real-valued function on Euclidean space with `WithLp.toLp 2` gives a
function on coordinate vectors. Its continuous-dual subdifferential is the image of the
Euclidean subdifferential under `EuclideanSpace.coordinateDual`, which identifies
Euclidean subgradient vectors with linear functionals on coordinate space.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

open Matrix
open WithLp (toLp ofLp)
open InnerProductSpace (toDualMap)

variable {n : ℕ}

/-- For any real-valued function on Euclidean space, precomposition with `toLp 2`
transports its subdifferential to coordinate space through the coordinate dual equivalence. -/
lemma EuclideanSpace.subdifferential_precompose_toLp
    (h : (EuclideanSpace ℝ (Fin n)) → ℝ) (x : Fin n → ℝ) :
    subdifferentialAt (fun y : Fin n → ℝ ↦ h (toLp 2 y)) x =
      EuclideanSpace.coordinateDual ''
        euclideanSubdifferentialAt h (toLp 2 x) := by
  ext g
  constructor
  · intro hg
    rw [subdifferentialAt, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff] at hg
    let z : (EuclideanSpace ℝ (Fin n)) :=
      toLp 2 ((((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap).symm g) :
        Fin n → ℝ)
    have hg_eq :
        EuclideanSpace.coordinateDual z = g := by
      -- The chosen `z` is defined by applying the inverse coordinate-dual equivalence to `g`.
      ext y
      simp [z, EuclideanSpace.coordinateDual]
    refine ⟨z, ?_, hg_eq⟩
    -- Pull the coordinate-space subgradient inequality back to the Euclidean model via `ofLp`.
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
      mem_subdifferential, is_subgradient_at_coe_iff]
    intro u
    have hu : h (toLp 2 (ofLp u)) ≥ h (toLp 2 x) + g (ofLp u - x) := hg (ofLp u)
    have hpair :
        g (ofLp u - x) = (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z) (u - toLp 2 x) := by
      rw [← hg_eq]
      calc
        (EuclideanSpace.coordinateDual z) (ofLp u - x)
            = (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z) (toLp 2 (ofLp u - x)) :=
              EuclideanSpace.coordinateDual_apply z (ofLp u - x)
        _ = (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z) (u - toLp 2 x) := by
            rfl
    have hu' : h u ≥ h (toLp 2 x) + g (ofLp u - x) := by
      simpa using hu
    simpa [hpair] using hu'
  · rintro ⟨z, hz, rfl⟩
    -- Push the Euclidean subgradient inequality forward along `toLp 2`.
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
      mem_subdifferential, is_subgradient_at_coe_iff] at hz
    rw [subdifferentialAt, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff]
    intro y
    have hy : h (toLp 2 y) ≥ h (toLp 2 x) + (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z) (toLp 2 y - toLp 2 x) :=
      hz (toLp 2 y)
    have hpair :
        (EuclideanSpace.coordinateDual z) (y - x) =
          (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z) (toLp 2 y - toLp 2 x) := by
      calc
        (EuclideanSpace.coordinateDual z) (y - x)
            = (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z) (toLp 2 (y - x)) :=
              EuclideanSpace.coordinateDual_apply z (y - x)
        _ = (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z) (toLp 2 y - toLp 2 x) := by
            rfl
    have hy' :
        h (toLp 2 y) ≥ h (toLp 2 x) +
          (EuclideanSpace.coordinateDual z)
            (y - x) := by
      rw [hpair]
      exact hy
    simpa using hy'
