/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective dimension under restriction of scalars

This leaf owns the resolution-theoretic bound that is independent of locality, finiteness, and
perfect derived models.  A projective resolution of the regular `S`-module over `R`, followed by a
projective resolution over `S`, gives the additive bound after restriction along `f : R →+* S`.
@stack 0929
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace ModuleCat.RestrictScalars

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

end ModuleCat.RestrictScalars
