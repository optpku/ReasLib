/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.AdicCompletion.Congruence
public import ReasLib.RingTheory.Henselian.Pair.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pair Henselization and adic completion

This file owns the canonical comparison maps between a Noetherian ring pair, its Henselization,
and its adic completion.

@stack 0AGV
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace RingPairCat

variable (X : RingPairCat.{u}) [IsNoetherianRing X.ring]
variable [henselianPairInclusion.IsRightAdjoint]

/-- The extension of the distinguished ideal of `X` to its adic completion. -/
@[stacks 0AGV "extended ideal in the adic completion"]
abbrev adicCompletionIdeal : Ideal (AdicCompletion X.ideal X.ring) :=
  Ideal.map (algebraMap X.ring (AdicCompletion X.ideal X.ring)) X.ideal

/-- The ring pair formed by the adic completion and the extended distinguished ideal. -/
@[stacks 0AGV "adic-completion ring pair"]
abbrev adicCompletionPair : RingPairCat.{u} :=
  pairOfIdeal (adicCompletionIdeal X)

/-- The map from the `I`-adic completion of `A` to the `I`-adic completion of the underlying
`A`-module of `A^h`. -/
@[stacks 0AGV "completion map to the Henselization"]
abbrev adicCompletionMapToHenselization :
    AdicCompletion X.ideal X.ring →ₗ[AdicCompletion X.ideal X.ring]
      AdicCompletion X.ideal (henselizationRing X) :=
  AdicCompletion.map X.ideal (Algebra.linearMap X.ring (henselizationRing X))

end RingPairCat
