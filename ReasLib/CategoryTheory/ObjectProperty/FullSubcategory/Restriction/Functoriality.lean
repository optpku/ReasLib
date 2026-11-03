/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of full-subcategory restriction

A categorical family of ambient functors that all carry `P` into `Q` induces
a categorical family of restricted functors.  This packages the identity and
composition laws once for all downstream specializations.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.ObjectProperty.FullSubcategory.restrict

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {S : Type u₃} [Category.{v₃} S]
variable {P : ObjectProperty C} {Q : ObjectProperty D}

end CategoryTheory.ObjectProperty.FullSubcategory.restrict
