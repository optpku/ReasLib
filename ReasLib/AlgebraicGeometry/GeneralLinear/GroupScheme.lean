/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.GeneralLinear.Scheme

/-!
# The general linear group scheme

This module equips the determinant-localized general linear scheme with its canonical group
object structure, records the matrix-multiplication comultiplication on its coordinate ring, and
constructs its base changes.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open scoped AlgebraicGeometry CategoryTheory.MonObj TensorProduct CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GeneralLinear

/-- The group of invertible matrices over the global sections of an object over `Spec(R)`. -/
def functorOfPointsObj {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] (T : (Over (Spec (CommRingCat.of R)))ᵒᵖ) : GrpCat.{u} :=
  GrpCat.of (Matrix.GeneralLinearGroup I Γ((unop T).left, ⊤))

/-- The point-group map induced by pullback of global sections. -/
def functorOfPointsMap {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] {T T' : (Over (Spec (CommRingCat.of R)))ᵒᵖ}
    (f : T ⟶ T') : functorOfPointsObj I T ⟶ functorOfPointsObj I T' :=
  GrpCat.ofHom (Matrix.GeneralLinearGroup.map (Scheme.Γ.map f.unop.left.op).hom)

namespace CoordinateRing

end CoordinateRing

namespace HomOver

end HomOver

namespace BaseChange

end BaseChange

end AlgebraicGeometry.GeneralLinear
