/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.Padics.Complex
public import ReasLib.RingTheory.Valuation.RankOneAdic

/-!
# Valuative relation on the p-adic complex integers

For a prime `p`, this module equips `PadicComplexInt p` with a valuative relation by
pulling back the valuation of `ℂ_[p]` along the algebra map. The resulting relation
compares p-adic complex integers by the values of their images in `ℂ_[p]`.
-/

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
