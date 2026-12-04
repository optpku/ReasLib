/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Coreflective
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Adjunction imports for modules with prescribed support

This module gathers the comparison imports for modules with prescribed support
together with the categorical machinery for restricting adjunctions and constructing
right adjoints to full subcategory inclusions from lifted equivalences.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end CategoryTheory.ModuleCat.SupportedOn
