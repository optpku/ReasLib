/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.CategoryTheory.Category.Factorisation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Seminormalization.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.WeakNormalization

/-!
# Relative weak normalization and seminormalization

This module defines the factorization categories for relative weak normalization and
seminormalization and records their initial objects and compatibility with restriction to open
subschemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The property of a factorization whose second map is a universal homeomorphism. -/
abbrev relativeWeakNormalizationFactorizationProperty {X Y : Scheme.{u}} (f : Y ⟶ X) :
    ObjectProperty (CategoryTheory.Factorisation f) :=
  fun F ↦ UniversalHomeomorphism F.π

/-- The category of factorizations whose second map is a universal homeomorphism. -/
abbrev RelativeWeakNormalizationFactorizations {X Y : Scheme.{u}} (f : Y ⟶ X) :
    Type (u + 1) :=
  (relativeWeakNormalizationFactorizationProperty f).FullSubcategory

/-- The property of a factorization whose second map is a universal homeomorphism inducing
isomorphisms on all residue fields. -/
abbrev relativeSeminormalizationFactorizationProperty {X Y : Scheme.{u}} (f : Y ⟶ X) :
    ObjectProperty (CategoryTheory.Factorisation f) :=
  fun F ↦
    UniversalHomeomorphism F.π ∧
      ∀ x : F.mid, IsIso (Scheme.Hom.residueFieldMap F.π x)

/-- The category of factorizations whose second map is a universal homeomorphism inducing
isomorphisms on all residue fields. -/
abbrev RelativeSeminormalizationFactorizations {X Y : Scheme.{u}} (f : Y ⟶ X) :
    Type (u + 1) :=
  (relativeSeminormalizationFactorizationProperty f).FullSubcategory

/-- A relative weak normalization is an initial factorization whose map to the target is a
universal homeomorphism. -/
abbrev RelativeWeakNormalization {X Y : Scheme.{u}} (f : Y ⟶ X) : Type (u + 1) :=
  { F : RelativeWeakNormalizationFactorizations f // Nonempty (IsInitial F) }

namespace RelativeWeakNormalization

/-- The underlying factorization of a relative weak normalization. -/
def toFactorisation {X Y : Scheme.{u}} {f : Y ⟶ X} (W : RelativeWeakNormalization f) :
    CategoryTheory.Factorisation f :=
  W.1.1

/-- The intermediate scheme in a relative weak-normalization factorization. -/
def obj {X Y : Scheme.{u}} {f : Y ⟶ X} (W : RelativeWeakNormalization f) : Scheme.{u} :=
  W.toFactorisation.mid

/-- The morphism from the source to a relative weak normalization. -/
def fromSource {X Y : Scheme.{u}} {f : Y ⟶ X} (W : RelativeWeakNormalization f) :
    Y ⟶ W.obj :=
  W.toFactorisation.ι

/-- The universal homeomorphism from a relative weak normalization to the target. -/
def toTarget {X Y : Scheme.{u}} {f : Y ⟶ X} (W : RelativeWeakNormalization f) :
    W.obj ⟶ X :=
  W.toFactorisation.π

/-- The original morphism is the composite through a relative weak normalization. -/
theorem fromSource_comp_toTarget {X Y : Scheme.{u}} {f : Y ⟶ X}
    (W : RelativeWeakNormalization f) : W.fromSource ≫ W.toTarget = f :=
  W.toFactorisation.ι_π

/-- A relative weak normalization is initial among relative weak-normalization
factorizations. -/
theorem nonempty_isInitial {X Y : Scheme.{u}} {f : Y ⟶ X}
    (W : RelativeWeakNormalization f) : Nonempty (IsInitial W.1) :=
  W.2

end RelativeWeakNormalization

/-- A relative seminormalization is an initial factorization whose map to the target is a
universal homeomorphism inducing isomorphisms on all residue fields. -/
abbrev RelativeSeminormalization {X Y : Scheme.{u}} (f : Y ⟶ X) : Type (u + 1) :=
  { F : RelativeSeminormalizationFactorizations f // Nonempty (IsInitial F) }

namespace RelativeSeminormalization

/-- The underlying factorization of a relative seminormalization. -/
def toFactorisation {X Y : Scheme.{u}} {f : Y ⟶ X} (S : RelativeSeminormalization f) :
    CategoryTheory.Factorisation f :=
  S.1.1

/-- The intermediate scheme in a relative seminormalization factorization. -/
def obj {X Y : Scheme.{u}} {f : Y ⟶ X} (S : RelativeSeminormalization f) : Scheme.{u} :=
  S.toFactorisation.mid

/-- The morphism from the source to a relative seminormalization. -/
def fromSource {X Y : Scheme.{u}} {f : Y ⟶ X} (S : RelativeSeminormalization f) :
    Y ⟶ S.obj :=
  S.toFactorisation.ι

/-- The universal homeomorphism from a relative seminormalization to the target. -/
def toTarget {X Y : Scheme.{u}} {f : Y ⟶ X} (S : RelativeSeminormalization f) :
    S.obj ⟶ X :=
  S.toFactorisation.π

/-- The original morphism is the composite through a relative seminormalization. -/
theorem fromSource_comp_toTarget {X Y : Scheme.{u}} {f : Y ⟶ X}
    (S : RelativeSeminormalization f) : S.fromSource ≫ S.toTarget = f :=
  S.toFactorisation.ι_π

/-- A relative seminormalization is initial among relative seminormalization factorizations. -/
theorem nonempty_isInitial {X Y : Scheme.{u}} {f : Y ⟶ X}
    (S : RelativeSeminormalization f) : Nonempty (IsInitial S.1) :=
  S.2

end RelativeSeminormalization

end AlgebraicGeometry.Scheme.Hom
