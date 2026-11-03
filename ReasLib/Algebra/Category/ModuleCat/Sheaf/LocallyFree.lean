/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism transport for locally free module sheaves

This leaf owns the site-generic closure API for Mathlib's
`SheafOfModules.IsLocallyFree` predicate.  The defining local-generator data remain in Mathlib;
this file only exposes the object-property and isomorphism interfaces used by downstream
comparison arguments.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}}
variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace IsLocallyFree

end IsLocallyFree

end SheafOfModules
