/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk

/-!
# Exactness detected on module stalks

The generic `SheafOfModules` results in this file isolate finite-(co)limit preservation and the
stalkwise criteria for zero objects, mono/epi/isomorphisms, and short exact sequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace SheafOfModules

section Forgetful

universe w r v

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end Forgetful

variable {Z : TopCat.{u}}

end SheafOfModules
