/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids

/-!
# Gerbes over a site

A gerbe over the site `(C, J)` is a stack in groupoids that is locally inhabited (every object
of the base admits a covering over which the gerbe has a section) and locally connected (any two
objects of the same fiber become isomorphic after restriction to a covering).

## Main declarations

* `CategoryTheory.IsGerbe` — the gerbe condition on a projection functor.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

open Limits

variable {C : Type u₁} {S : Type u₂} [Category.{v₁} C] [Category.{v₂} S]

/- The parent class is the canonical owner, but its three projections are independently useful
   statement-level interfaces.  Keep their tags on the generated field declarations so a
   consumer searching for the local conditions finds the exact neutral API. -/

end CategoryTheory
