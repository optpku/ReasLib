/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.StageMaps
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor vanishing along adic stage inclusions

This leaf owns the uniform, all-degree form of the ideal-power Tor vanishing statement.  The
map is the canonical `subtypeTorMap`; the derived tensor argument belongs to the proof layer and
does not appear in the public statement.

@stack 0FXN
@stack 0927
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower.Tor

variable {A : Type u} [CommRing A]

#guard_msgs(drop info) in
#synth HasProjectiveResolutions (ModuleCat.{u} A)

/-- The map on `Tor_p` induced by the inclusion of an adic stage is eventually zero. -/
@[stacks 0FXN "eventual adic-stage Tor vanishing"]
def EventuallyZero (I : Ideal A) (M N : ModuleCat A) (p : ℕ) : Prop :=
  ∃ c : ℕ, ∀ n, c ≤ n → subtypeTorMap I M N n p = 0

/-- A single positive adic stage kills the induced maps in every Tor degree. -/
@[stacks 0FXN "uniform all-degree adic-stage Tor vanishing"]
def UniformZero (I : Ideal A) (M N : ModuleCat A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ p : ℕ, subtypeTorMap I M N n p = 0

end CategoryTheory.DerivedCategory.IdealPower.Tor
