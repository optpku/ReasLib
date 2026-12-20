/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Fppf.Local
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf
public import Mathlib.CategoryTheory.Sites.Point.Presheaf
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation

/-!
# Represented fiber functors for the fppf site

A ring map from (A) to (B) gives the affine object `Spec B ⟶ Spec A` over
`Spec A`. The associated fiber functor sends an affine scheme over `Spec A`
to the type of maps from this object to that scheme over `Spec A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.FppfPoint

/-- The affine object associated to a ring map. -/
noncomputable def specObj {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    (Scheme.Spec.obj (op (CommRingCat.of A))).AffineOver :=
  Scheme.AffineOver.mk (Scheme.Spec.obj (op (CommRingCat.of B))) inferInstance
    (Spec.map (CommRingCat.ofHom f))

/-- The represented fiber functor associated to a ring map. -/
abbrev fiber {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    (Scheme.Spec.obj (op (CommRingCat.of A))).AffineOver ⥤ Type (u + 1) :=
  shrinkYoneda.{u + 1}.flip.obj (op (specObj f))

end AlgebraicGeometry.Scheme.FppfPoint

end
