/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Corepresentable
public import ReasLib.RingTheory.DividedPowers.Category.Limits

@[expose] public section

/-!
# Corepresentability of Functors on Divided Power Rings

This leaf turns a uniform cardinal bound on sources of elements into the small generating family
used by the standard corepresentability criterion.
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Functor

namespace HasBoundedElementSources

end HasBoundedElementSources

end CategoryTheory.Functor
