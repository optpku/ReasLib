/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gateaux.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Choose

/-!
# Gâteaux derivatives in Euclidean coordinates

Where both derivatives exist on an open Euclidean set, each column of the
Fréchet Jacobian in the standard bases is the Gâteaux derivative applied
to the corresponding input basis vector.

On an open convex set, the scalar mean-value theorem applies separately
to each output coordinate along a segment. For each coordinate, the
increment equals that coordinate of the Gâteaux derivative applied to the
displacement at some point of the segment. The parameter may depend on
the output coordinate.
-/

public section

open scoped Topology

variable {n m : ℕ}

/-- When the Fréchet derivative and the Gâteaux derivative within an open set
both exist at a point of the set, the standard-basis matrix of the Fréchet
derivative has entries given by the coordinates of the Gâteaux derivative
on the corresponding input basis vectors. -/
theorem jacobianMatrix_eq_gateauxDerivativeMatrix
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hD_open : IsOpen D)
    (hx : x ∈ D)
    (hGateaux : IsGateauxDerivativeWithinAt ℝ D F x B)
    (hF : HasFDerivAt F A x) :
    LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        A.toLinearMap =
      Matrix.of fun i j ↦ (B ((EuclideanSpace.basisFun (Fin n) ℝ) j)) i := by
  -- First identify the Fréchet and Gateaux derivatives, then evaluate matrix entries.
  rw [gateauxDerivative_eq_fderiv hD_open hx hGateaux hF]
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- For a Gâteaux differentiable map on an open convex Euclidean set, each output
coordinate of the increment along a segment equals that coordinate of the
Gâteaux derivative applied to the displacement at some parameter in `[0, 1]`. -/
theorem meanValue_exists_component_parameters
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin m))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hx : x ∈ D)
    (hy : y ∈ D) :
    ∃ t : Fin m → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, (F y - F x) i = (F' (x + (t i) • (y - x)) (y - x)) i := by
  let _ := hD_open
  classical
  have hcoord :
      ∀ i : Fin m, ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
        (F y - F x) i = (F' (x + t • (y - x)) (y - x)) i := by
    intro i
    let proj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Fin m => ℝ) i
    let g : ℝ → ℝ := fun s ↦ (F (x + s • (y - x))) i
    have hcont :
        ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      have hseg :
          ContinuousWithinAt
            (fun s : ℝ ↦ F (AffineMap.lineMap x y s))
            (Set.Icc (0 : ℝ) 1)
            t := by
        -- The segment pullback is continuous at every parameter because it has a derivative there.
        exact
          (segmentHasDerivWithinAt_of_isGateauxDerivativeWithinAt
            (F := F) (F' := F') hD_convex hGateaux hx hy t ht).continuousWithinAt
      have hproj :
          ContinuousWithinAt
            (fun s : ℝ ↦ proj (F (AffineMap.lineMap x y s)))
            (Set.Icc (0 : ℝ) 1)
            t := by
        -- Scalarize the segment pullback with the coordinate projection.
        exact proj.continuous.continuousAt.comp_continuousWithinAt hseg
      simpa [g, proj, AffineMap.lineMap_apply_module', add_comm] using hproj
    have hderiv :
        ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt g ((F' (x + t • (y - x)) (y - x)) i) t := by
      intro t ht
      have hseg :
          HasDerivAt
            (fun s : ℝ ↦ F (AffineMap.lineMap x y s))
            (F' (AffineMap.lineMap x y t) (y - x))
            t := by
        -- Upgrade the segment derivative to an ordinary derivative at interior parameters.
        exact
          (segmentHasDerivWithinAt_of_isGateauxDerivativeWithinAt
            (F := F) (F' := F') hD_convex hGateaux hx hy t (Set.mem_Icc_of_Ioo ht)).hasDerivAt
            (Icc_mem_nhds ht.1 ht.2)
      have hproj :
          HasDerivAt
            (fun s : ℝ ↦ proj (F (AffineMap.lineMap x y s)))
            ((F' (AffineMap.lineMap x y t) (y - x)) i)
            t := by
        -- Compose the vector-valued derivative with the coordinate projection.
        exact HasFDerivAt.comp_hasDerivAt t proj.hasFDerivAt hseg
      simpa [g, proj, AffineMap.lineMap_apply_module', add_comm] using hproj
    obtain ⟨t, ht, hmvt⟩ :=
      exists_hasDerivAt_eq_slope g
        (fun s ↦ (F' (x + s • (y - x)) (y - x)) i)
        zero_lt_one
        hcont
        hderiv
    refine ⟨t, Set.mem_Icc_of_Ioo ht, ?_⟩
    -- Rewrite the mean-value slope back into the desired component identity.
    simpa [g, AffineMap.lineMap_apply_module', add_comm, sub_eq_add_neg] using hmvt.symm
  choose t ht hEq using hcoord
  refine ⟨t, ht, hEq⟩
