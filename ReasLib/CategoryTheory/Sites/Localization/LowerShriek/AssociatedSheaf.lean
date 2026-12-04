/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaves on localized sites

This module re-exports the Grothendieck topology on a slice category, where a sieve covers
exactly when its underlying sieve covers in the original site, and the theory of
category-valued sheaves on a site. It also re-exports sheaf pullback as a left adjoint to
pushforward, with a construction by left Kan extension followed by sheafification.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Functor.sheafPullbackConstruction

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [h_locallySmall : LocallySmall.{w} C]

include h_locallySmall

