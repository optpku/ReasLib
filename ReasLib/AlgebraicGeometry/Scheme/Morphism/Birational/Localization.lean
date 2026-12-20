/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.GenericPoints
public import ReasLib.RingTheory.Localization.BasicOpen

/-!
# Birational Localization Morphisms

This module records birationality and a principal-open obstruction for the
spectrum morphism induced by localization at an arbitrary submonoid.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.LocalizationMorphism

noncomputable section

/-- The spectrum morphism induced by the localization map `A → Localization S`. -/
abbrev hom (A : Type u) [CommRing A] (S : Submonoid A) :
    Spec (CommRingCat.of (Localization S)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization S)))

end

end AlgebraicGeometry.LocalizationMorphism
