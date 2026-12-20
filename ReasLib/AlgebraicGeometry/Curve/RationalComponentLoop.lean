/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Logic.Equiv.Fin.Rotate
public import ReasLib.AlgebraicGeometry.Curve.RationalCycle

/-!
# Rational-component loops in nodal curves
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- An irreducible component of a scheme over a field, viewed as a scheme over `k`. -/
def irreducibleComponentOver {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk (X.left.irreducibleComponentSubschemeι Z ≫ X.hom)

/-- The structure morphism of `irreducibleComponentOver X Z` is the component
immersion followed by the structure morphism of `X`. -/
theorem irreducibleComponentOver_hom {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) :
    (irreducibleComponentOver X Z).hom =
      X.left.irreducibleComponentSubschemeι Z ≫ X.hom := rfl

end AlgebraicGeometry.Scheme.Hom
