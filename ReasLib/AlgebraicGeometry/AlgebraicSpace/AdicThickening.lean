/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.PNat.Basic
public import ReasLib.AlgebraicGeometry.Scheme.AdicThickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-!
# Adic thickenings of an algebraic space over an affine base

For an ideal `I` of a ring `A` and an algebraic space `X` over `Spec(A)`,
the adic stage `S_n` is `Spec(A ⧸ I^n)` as an algebraic space over `Spec(A)`,
and the adic stage `X_n` is the chosen fibre product `X ×_S S_n`. Successor
maps are induced by `Scheme.AdicThickening.specTransition`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AdicThickening

variable {A : Type u} [CommRing A]

/-- The spectrum `S_n = Spec(A ⧸ I^n)` of an adic stage, as an algebraic space
over `Spec(A)`. -/
def spec (I : Ideal A) (n : ℕ+) : AlgebraicSpace (Spec (CommRingCat.of A)) :=
  ofOver (Over.mk (Scheme.AdicThickening.toAmbient I n))

/-- The canonical morphism `S_n ⟶ S` of algebraic spaces over `Spec(A)`. -/
def toAmbient (I : Ideal A) (n : ℕ+) :
    spec I n ⟶ ofOver (Over.mk (𝟙 (Spec (CommRingCat.of A)))) :=
  ofOverHomMk (Scheme.AdicThickening.toAmbient I n)
    (Category.comp_id (Scheme.AdicThickening.toAmbient I n))

/-- The closed immersion `S_n ⟶ S_{n+1}` induced by `A ⧸ I^{n+1} ⟶ A ⧸ I^n`. -/
def specTransition (I : Ideal A) (n : ℕ+) : spec I n ⟶ spec I (n + 1) :=
  ofOverHomMk (Scheme.AdicThickening.specTransition I n)
    (Scheme.AdicThickening.specTransition_comp_toAmbient I n)

end AlgebraicGeometry.AlgebraicSpace.AdicThickening
