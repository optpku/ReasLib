/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import ReasLib.CategoryTheory.Sites.Action.JointlySurjective
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Restriction between jointly-surjective action sites

The reusable site-theoretic facts for restriction of actions along a monoid homomorphism live
here, independently of any later sheaf or point calculation.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace Action

end Action
