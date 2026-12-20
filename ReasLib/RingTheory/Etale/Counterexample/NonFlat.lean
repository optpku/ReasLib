/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Flat

/-!
# A Hahn series valuation ring for the nonflat étale example

For a field `k`, the additive order of a Hahn series with rational exponents
induces the multiplicative valuation `HahnSeries.ratValuation`.
The module defines its valuation ring, consisting of series of nonnegative order
together with zero, and the canonical map from that ring to its residue field.
-/

@[expose] public section

universe u

namespace HahnSeries

/-- The multiplicative valuation on Hahn series `k⟦ℚ⟧` associated to the
additive order valuation. -/
noncomputable def ratValuation (k : Type u) [Field k] :
    Valuation k⟦ℚ⟧ (Multiplicative (WithTop ℚ)ᵒᵈ) :=
  (addVal ℚ k).toValuation

/-- The valuation ring of `k⟦ℚ⟧` for the rational-order Hahn valuation. -/
noncomputable abbrev ratInteger (k : Type u) [Field k] :=
  (ratValuation k).integer

/-- The residue map of the rational-order Hahn valuation ring. -/
noncomputable def ratResidue (k : Type u) [Field k] :
    ratInteger k →+* IsLocalRing.ResidueField (ratInteger k) :=
  IsLocalRing.residue (ratInteger k)

end HahnSeries

namespace RingHom

end RingHom
