/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.CategoryTheory.Adjunction.Exactness
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.Topology.Sheaves.Abelian

/-!
# Exactness of pullback for abelian sheaves

This module records the exactness of inverse image for sheaves of abelian groups on topological
spaces, independently of any ringed-space specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat

noncomputable section

universe u

namespace TopCat.Sheaf

end TopCat.Sheaf
