/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.FractionRing.SubringPair

/-!
# Valuation-theoretic properties of fraction-subring pairs

This leaf adds valuation hypotheses to `FractionRing.SubringPair`.  The core
intersection and tensor comparison map remain in the smaller ring-theoretic
leaf, so consumers without valuation arguments do not import this material.
-/

@[expose] public section

universe u

namespace FractionRing.SubringPair

variable {K : Type u} [Field K]

/-- A fraction-subring pair is dominated by a discrete valuation subring of
the ambient field. -/
@[stacks 09N0 "dominating discrete valuation subring"]
def HasDominatingDVR (P : FractionRing.SubringPair K) : Prop :=
  ∃ V : ValuationSubring K,
    P.left ≤ V.toSubring ∧ P.right ≤ V.toSubring ∧ IsDiscreteValuationRing V

end FractionRing.SubringPair
