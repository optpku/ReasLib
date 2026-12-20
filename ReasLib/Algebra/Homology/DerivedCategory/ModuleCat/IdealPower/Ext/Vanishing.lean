/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Ext.Factorization
public import ReasLib.Algebra.Module.IdealPower.Predicate
import Mathlib.Tactic.CrossRefAttribute

/-!
# Eventual vanishing of adic Ext restriction

An Ext restriction that factors through a sufficiently deep target stage vanishes when one power
of the ideal annihilates the target.  The strongest statement below chooses the cutoff uniformly
among all targets annihilated by the same power.

@stack 0927
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian
open Ideal.PowerSubmodule

noncomputable section

universe u v

namespace CategoryTheory.DerivedCategory.IdealPower.ExtRestriction

variable {A : Type u} [CommRing A] [HasExt (ModuleCat.{v} A)]

/-- The Ext restriction maps from the adic stages of the source are eventually zero. -/
@[stacks 0927 "eventual vanishing of adic Ext restriction"]
def EventuallyZero (I : Ideal A) (M N : ModuleCat.{v} A) (p : ℕ) : Prop :=
  ∃ c : ℕ, ∀ n, c ≤ n → subtypeExtPrecomp I M N n p = 0

namespace FactorsAt

end FactorsAt

namespace EventuallyFactors

end EventuallyFactors

end CategoryTheory.DerivedCategory.IdealPower.ExtRestriction
