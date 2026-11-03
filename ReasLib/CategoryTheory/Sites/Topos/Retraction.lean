/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.FullyFaithful
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Retractions from continuous and cocontinuous site functors

This leaf records the topos-level retraction supplied by a fully faithful site
functor that is both continuous and cocontinuous, together with its localized
form on over-categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe w vC vD uC uD

namespace CategoryTheory.Functor

namespace Retraction

end Retraction

end CategoryTheory.Functor
