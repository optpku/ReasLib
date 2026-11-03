/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CompletionRestriction

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.DerivedCoextension

noncomputable section

universe u

/- Lemma 52.6.6: for `alpha : O ⟶ O'`, the inverse image of the objects derived complete
with respect to `I` under derived restriction of scalars is precisely the class of objects
derived complete with respect to the extended ideal `I O'`. -/

