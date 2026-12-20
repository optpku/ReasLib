/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic

/-!
# Standard syntomic scheme morphisms

For morphisms between affine schemes, the standard syntomic condition is the
relative global complete-intersection condition on global sections.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- An affine morphism is standard syntomic when its global-sections ring
homomorphism is a relative global complete intersection. -/
@[stacks 01UC "standard syntomic morphism"]
abbrev StandardSyntomic [IsAffine X] [IsAffine S] : Prop :=
  let _ : Algebra (Scheme.Γ.obj (Opposite.op S)) (Scheme.Γ.obj (Opposite.op X)) :=
    (CommRingCat.Hom.hom (Scheme.Hom.appTop f)).toAlgebra
  Algebra.IsRelativeGlobalCompleteIntersection
    (Scheme.Γ.obj (Opposite.op S)) (Scheme.Γ.obj (Opposite.op X))

end AlgebraicGeometry
