/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.CategoryTheory.ObjectProperty.Over.Basic

/-!
# Finite-presentation approximation of affine universal homeomorphisms

This module records filtered-colimit presentations of affine universal homeomorphisms by
finitely presented algebras, with an optional residue-field isomorphism condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry.UniversalHomeomorphism

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The property of an `A`-algebra over `B` being finitely presented over `A` and inducing a
universal homeomorphism on spectra. -/
abbrev finitePresentationOverProperty : ObjectProperty (Over (CommAlgCat.of A B)) := fun C ↦
  Algebra.FinitePresentation A C.left ∧
    UniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap A C.left)))

/-- The property of an `A`-algebra over `B` being finitely presented over `A`, inducing a
universal homeomorphism on spectra, and inducing isomorphisms on residue fields. -/
abbrev finitePresentationResidueFieldIsoOverProperty :
    ObjectProperty (Over (CommAlgCat.of A B)) := fun C ↦
  Algebra.FinitePresentation A C.left ∧
    (let f : Spec (CommRingCat.of C.left) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A C.left))
    UniversalHomeomorphism f ∧
      ∀ x : Spec (CommRingCat.of C.left), IsIso (f.residueFieldMap x))

end AlgebraicGeometry.UniversalHomeomorphism
