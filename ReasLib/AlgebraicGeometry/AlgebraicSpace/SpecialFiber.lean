/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-!
# Special fibres of algebraic spaces

The quotient map of a ring determines a morphism of algebraic spaces over its
spectrum. Pulling back along this morphism gives the special fibre over an ideal.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {A : Type u} [CommRing A]

/-- The morphism `Spec(A ⧸ I) ⟶ Spec A` induced by the quotient map, viewed as a
morphism of algebraic spaces over `Spec A`. -/
abbrev specQuotientι (I : Ideal A) :
    ofOver (Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) ⟶
      ofOver (Over.mk (𝟙 (Spec (CommRingCat.of A)))) :=
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  SchemeRealization.ofOverMap (Over.homMk q (Category.comp_id q))

end AlgebraicGeometry.AlgebraicSpace
