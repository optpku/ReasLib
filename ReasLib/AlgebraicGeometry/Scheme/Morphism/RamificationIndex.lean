/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Stalk

/-!
# Ramification index of a scheme morphism at a point

A morphism `f : X ⟶ Y` makes the stalk at a point `x` of `X` an algebra over the
stalk at `f x` of `Y`. The definition `Scheme.Hom.ramificationIndexAt` applies the
ideal-theoretic ramification index to the maximal ideal of the source stalk in
this algebra.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The ramification index of a scheme morphism at a point, computed from its induced stalk
algebra and the maximal ideal of the source stalk. -/
noncomputable def ramificationIndexAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : ℕ :=
  @Ideal.ramificationIdx (X.presheaf.stalk x) _
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (Y.presheaf.stalk (f x)) _ (f.stalkAlgebra x)

end AlgebraicGeometry.Scheme.Hom
