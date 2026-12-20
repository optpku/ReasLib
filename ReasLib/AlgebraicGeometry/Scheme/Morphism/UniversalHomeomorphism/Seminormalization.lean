/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Seminormal
public import ReasLib.RingTheory.Seminormal

/-!
# Absolute weak normalization and seminormalization

This module defines categories of commutative algebras and schemes whose structure morphisms are
universal homeomorphisms, with or without residue-field isomorphisms, and records their
normalization objects and universal properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry

/-- The property of an `A`-algebra whose affine spectrum map to `Spec A` is a universal
homeomorphism. -/
@[stacks 0EUR]
abbrev absoluteWeakNormalizationAlgebraProperty (A : Type u) [CommRing A] :
    ObjectProperty (CommAlgCat.{u} A) :=
  fun B : CommAlgCat.{u} A ↦
    UniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap A B)))

/-- The category of `A`-algebras whose affine spectrum maps are universal homeomorphisms. -/
@[stacks 0EUR]
abbrev AbsoluteWeakNormalizationAlgebras (A : Type u) [CommRing A] : Type (u + 1) :=
  (absoluteWeakNormalizationAlgebraProperty A).FullSubcategory

/-- The property of an `A`-algebra whose affine spectrum map to `Spec A` is a universal
homeomorphism and induces isomorphisms on all residue fields. -/
@[stacks 0EUR]
abbrev seminormalizationAlgebraProperty (A : Type u) [CommRing A] :
    ObjectProperty (CommAlgCat.{u} A) :=
  fun B : CommAlgCat.{u} A ↦
    let f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A B))
    UniversalHomeomorphism f ∧ ∀ x : Spec (CommRingCat.of B), IsIso (f.residueFieldMap x)

/-- The category of `A`-algebras whose affine spectrum maps are universal homeomorphisms and
induce isomorphisms on all residue fields. -/
@[stacks 0EUR]
abbrev SeminormalizationAlgebras (A : Type u) [CommRing A] : Type (u + 1) :=
  (seminormalizationAlgebraProperty A).FullSubcategory

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- The category of universal homeomorphisms to a scheme. -/
@[stacks 0EUS]
abbrev AbsoluteWeakNormalizationOver (X : Scheme.{u}) : Type (u + 1) :=
  (CategoryTheory.MorphismProperty.overObj
    (@UniversalHomeomorphism : MorphismProperty Scheme.{u}) (X := X)).FullSubcategory

/-- The property of a scheme over `X` whose structure morphism is a universal homeomorphism and
induces isomorphisms on all residue fields. -/
@[stacks 0EUS]
abbrev seminormalizationOverProperty (X : Scheme.{u}) : ObjectProperty (Over X) :=
  fun Y : Over X ↦
    UniversalHomeomorphism Y.hom ∧
      ∀ y : Y.left, IsIso (Scheme.Hom.residueFieldMap Y.hom y)

/-- The category of universal homeomorphisms to a scheme that induce isomorphisms on all residue
fields. -/
@[stacks 0EUS]
abbrev SeminormalizationOver (X : Scheme.{u}) : Type (u + 1) :=
  (seminormalizationOverProperty X).FullSubcategory

end AlgebraicGeometry.Scheme
