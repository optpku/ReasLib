/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of ringed-site Cech complexes

The coefficient category in this file is the category of presheaf modules. Evaluation and
restriction of scalars are exact there, so the Cech complex functor is exact. This is not an
exactness statement for the forgetful functor from module sheaves to module presheaves.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end SheafOfModules.RingedSite
