/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.NumberTheory.Padics.Complex
public import ReasLib.RingTheory.Valuation.RankOneAdic

@[expose] public section

noncomputable section

open IsLocalRing ValuationRing.Adic

namespace PadicComplexInt

/-- The valuative relation induced by restricting the `p`-adic complex valuation. -/
instance instValuativeRel (p : ℕ) [Fact p.Prime] :
    ValuativeRel (PadicComplexInt p) :=
  ValuativeRel.ofValuation <|
    (PadicComplex.valued p).v.comap (algebraMap (PadicComplexInt p) ℂ_[p])

end PadicComplexInt
