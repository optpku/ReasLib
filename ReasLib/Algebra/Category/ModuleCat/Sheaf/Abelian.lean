/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite

/-!
# Abelian category imports for sheaves of modules

This module brings together the basic theory of abelian categories and the theory of
modules on ringed sites, including the abelian structure for sheaves of modules and
restriction of scalars along a morphism of ring sheaves on the same site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w z

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {O : Sheaf J RingCat.{w}} [UnivLE.{max u v, z}]

end SheafOfModules
