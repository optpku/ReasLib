/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Functorial
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# Existence of Grothendieck Spectral Sequences

This file specializes the neutral realization API to the canonical bounded-below right-derived
functors.  The hypotheses are the source-level ones: two left-exact functors, enough injectives
in the first two abelian categories, and right acyclicity of the images of injective objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe wA wB wC v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived.Grothendieck

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
variable [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C] [EnoughInjectives A] [EnoughInjectives B]
variable (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]

end CategoryTheory.Functor.RightDerived.Grothendieck
