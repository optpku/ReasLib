/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Adjunction.Basic
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction

@[expose] public section

/-!
# Adjunctions on homotopy categories

This module transports an adjunction of additive functors to the homotopy categories of cochain
complexes. The Hom-set equivalence is defined directly on quotient representatives, which keeps
the computational part available to derived-functor constructions.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Adjunction

namespace mapHomotopyCategoryCoreHomEquiv

end mapHomotopyCategoryCoreHomEquiv

end CategoryTheory.Adjunction
