/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Data.ZMod.Basic
public import ReasLib.CategoryTheory.Action.Coinduction
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import ReasLib.CategoryTheory.Sites.Action.JointlySurjective
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Counterexamples for action sites

This leaf packages the smallest action-site counterexample to finite-colimit
preservation of continuous direct image along restriction.
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Action.Counterexample.TwoPoint

/-- The inclusion of the trivial group into the cyclic group of order two. -/
abbrev inclusion : PUnit →* Multiplicative (ZMod 2) := 1

/-- The two-element set with the trivial action of the trivial group. -/
abbrev trivialBool : Action (Type 0) PUnit := Action.trivial PUnit Bool

/-- Evaluation at the identity on maps coinduced from the trivial two-element action. -/
def evalOne : CoinducedMap inclusion trivialBool → Bool :=
  coinducedEvalOne inclusion trivialBool

end CategoryTheory.Action.Counterexample.TwoPoint
