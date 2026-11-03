/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.LinearSystem.VanishingLocus
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.FieldPoint
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Coincidence
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.PointSum
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheaf.Inclusion
public import ReasLib.AlgebraicGeometry.Scheme.Module.NegTwist
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Linear-system incidence with point-sum divisors

The universal point-sum divisor and the tautological zero scheme determine a
canonical incidence ideal on projective space times a cartesian power of a curve.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SchemeOverField
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LinearSystem

variable {k : Type u} [Field k]

/-- The morphism from `ℙ^n ×_k X^(r+1)` to `ℙ^n ×_k X^r` retaining the projective
coordinate and forgetting the zeroth curve coordinate. -/
noncomputable def pointSumProjection (X : SchemeOverField k) (n r : ℕ) :
    product (tensorPower X (r + 1)) n ⟶ product (tensorPower X r) n :=
  pullback.lift (fst (tensorPower X (r + 1)) n)
    (snd (tensorPower X (r + 1)) n ≫
      (CartesianMonoidalCategory.snd X (tensorPower X r)).left) (by
        exact pullback.condition.trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun f ↦ snd (tensorPower X (r + 1)) n ≫ f)
              (Over.w (CartesianMonoidalCategory.snd X (tensorPower X r))))).symm)

/-- The morphism from `ℙ^n ×_k X^(r+1)` to `ℙ^n ×_k X` retaining the projective
coordinate and the zeroth curve coordinate. -/
noncomputable def pointSumEvaluation (X : SchemeOverField k) (n r : ℕ) :
    product (tensorPower X (r + 1)) n ⟶ product X n :=
  pullback.lift (fst (tensorPower X (r + 1)) n)
    (snd (tensorPower X (r + 1)) n ≫ (coord X (r + 1) 0).left) (by
      rw [Category.assoc, Over.w]
      exact pullback.condition)

end AlgebraicGeometry.LinearSystem
