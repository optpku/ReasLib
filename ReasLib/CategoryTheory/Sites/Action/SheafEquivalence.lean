/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Topology.Sheaves.PUnit
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.Action.JointlySurjective
public import ReasLib.CategoryTheory.Sites.Action.LeftRegular

/-!
# Sheaves on the jointly-surjective action site

This module owns the equivalence between `G`-sets and sheaves for the jointly-surjective topology
on `G`-sets.  Its quasi-inverse is evaluation on the left-regular `G`-set, equipped with the
action induced by right translations.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe u v

namespace CategoryTheory

namespace Action.SheafEquivalence

section

variable (G : Type u) [Monoid G]

namespace LeftRegular

end LeftRegular

namespace Counit

end Counit

end

end Action.SheafEquivalence

end CategoryTheory
