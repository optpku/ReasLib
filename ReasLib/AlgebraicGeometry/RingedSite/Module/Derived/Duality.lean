/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import ReasLib.CategoryTheory.Monoidal.Closed.TensorInternalHom
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Closed-monoidal duality for derived module sheaves

This leaf owns the ringed-site specialization of the generic closed-monoidal dual and its
evaluation maps.  Chapter 21 entries only recall these declarations; downstream developments can
import this file without depending on a chapter facade.
-/

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

set_option quotPrecheck false in
local notation:20 A " ⟹ " B:19 => (ihom A).obj B

section Additive

end Additive

end

end SheafOfModules.RingedSite

end
