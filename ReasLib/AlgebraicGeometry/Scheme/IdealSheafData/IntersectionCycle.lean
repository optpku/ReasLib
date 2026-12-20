/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionMultiplicity

/-!
# Intersection cycles of closed subschemes

This module defines the expected dimension and the cycle obtained from the Serre
intersection multiplicities of two properly intersecting closed subschemes.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The expected dimension of the intersection of two integral closed subschemes of a
variety, measured by the relative dimension function over the base field. -/
noncomputable def expectedIntersectionDimension {k : Type u} [Field k]
    (X : SchemeOverField k) [Variety X] (V W : X.left.IdealSheafData)
    [IsIntegral V.subscheme] [IsIntegral W.subscheme] : ℤ :=
  X.hom.relativeDimensionFunction (fun _ ↦ 0)
      (V.subschemeι (genericPoint V.subscheme)) +
    X.hom.relativeDimensionFunction (fun _ ↦ 0)
      (W.subschemeι (genericPoint W.subscheme)) -
    X.hom.relativeDimensionFunction (fun _ ↦ 0) (genericPoint X.left)

end AlgebraicGeometry.Scheme.IdealSheafData
