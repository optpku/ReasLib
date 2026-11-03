/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import ReasLib.CategoryTheory.Adjunction.Abelian
public import ReasLib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
import Mathlib.Tactic.CrossRefAttribute

/-!
# Direct image of sheaves of abelian groups

This file transfers epimorphism preservation from the underlying type-valued direct image to the
direct image of sheaves of abelian groups. Together with the generic exactness criterion for right
adjoints, it gives atomic exactness criteria for continuous direct image.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Functor.AbelianPushforward

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (u : C ⥤ D) [u.IsContinuous J K]

namespace Comparison

variable {G : Sheaf K (Type w) ⥤ Sheaf J (Type w)}

end Comparison

end CategoryTheory.Functor.AbelianPushforward
