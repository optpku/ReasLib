/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszlo
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.ModuleCech
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation

/-!
# Morphism properties under Beauville–Laszlo affine glueing

For a Beauville–Laszlo glueing pair, the canonical equivalence on affine glueable
algebraic spaces detects finite morphisms, closed immersions, flat morphisms,
finite-type morphisms, flat finitely presented morphisms, and étale morphisms
componentwise on affine triples. The corresponding algebraic criterion detects
these properties after localization and tensor base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing

/-- The six morphism properties finite, closed immersion, flat, finite type,
flat and of finite presentation, and étale. -/
inductive AffineMorphismKind : Type where
  /-- Finite morphisms of algebraic spaces. -/
  | finite
  /-- Closed immersions of algebraic spaces. -/
  | closedImmersion
  /-- Flat morphisms of algebraic spaces. -/
  | flat
  /-- Finite type morphisms of algebraic spaces. -/
  | finiteType
  /-- Morphisms that are flat and of finite presentation. -/
  | flatFinitePresentation
  /-- Étale morphisms of algebraic spaces. -/
  | etale

namespace AffineMorphismKind

/-- The algebraic-space morphism property associated to an affine morphism kind. -/
def property (P : AffineMorphismKind) {S : Scheme.{u}} :
    MorphismProperty (AlgebraicSpace S) :=
  match P with
  | .finite => (@AlgebraicSpace.IsFinite S : MorphismProperty (AlgebraicSpace S))
  | .closedImmersion =>
      (@AlgebraicSpace.IsClosedImmersion S : MorphismProperty (AlgebraicSpace S))
  | .flat => (@AlgebraicSpace.Flat S : MorphismProperty (AlgebraicSpace S))
  | .finiteType => (@AlgebraicSpace.FiniteType S : MorphismProperty (AlgebraicSpace S))
  | .flatFinitePresentation =>
      ((@AlgebraicSpace.Flat S : MorphismProperty (AlgebraicSpace S)) ⊓
        (@AlgebraicSpace.FinitePresentation S : MorphismProperty (AlgebraicSpace S)))
  | .etale => (@AlgebraicSpace.Etale S : MorphismProperty (AlgebraicSpace S))

/-- The ring-homomorphism property associated to an affine morphism kind. -/
def ringHom (P : AffineMorphismKind) {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) : Prop :=
  match P with
  | .finite => φ.Finite
  | .closedImmersion => Function.Surjective φ
  | .flat => φ.Flat
  | .finiteType => φ.FiniteType
  | .flatFinitePresentation => φ.Flat ∧ φ.FinitePresentation
  | .etale => φ.Etale

end AffineMorphismKind

end AlgebraicGeometry.AlgebraicSpace.BeauvilleLaszloGlueing
