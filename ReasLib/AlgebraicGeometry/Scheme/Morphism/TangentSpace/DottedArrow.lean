/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.DualNumber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.DualNumber

/-!
# Dotted-arrow tangent spaces

This leaf identifies dual-number lifts of a point over a scheme morphism with
the relative-derivation model of its tangent space and transports the canonical
vector-space structure across that identification.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DualNumber

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A dotted tangent arrow at `x` over `f : X ⟶ S` is a morphism from the
dual-number spectrum to `X` whose closed point is `x` and whose composite with
`f` is the canonical dual-number point over `f x`. -/
def DottedTangentArrow {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :=
  { θ : Spec (CommRingCat.of ((X.residueField x)[ε])) ⟶ X //
    dualNumberPointInclusion x ≫ θ = X.fromSpecResidueField x ∧
      θ ≫ f = dualNumberToBasePoint f x ≫ S.fromSpecResidueField (f x) }

end AlgebraicGeometry.Scheme.Hom
