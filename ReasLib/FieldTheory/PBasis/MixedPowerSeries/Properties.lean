/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.ZMod
public import ReasLib.FieldTheory.PBasis
public import ReasLib.FieldTheory.PBasis.MixedPowerSeries
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Properties of mixed power-series rings attached to a p-basis

This leaf owns the domain, characteristic, intersection, directedness, and finiteness properties
of the explicit mixed-power construction from `FieldExtension.PBasis.MixedPowerSeries`.

@stack 07P5
-/

@[expose] public section

noncomputable section

universe u v w z

namespace FieldExtension.PBasis

namespace mixedPowerSeriesPolynomialRing

end mixedPowerSeriesPolynomialRing

namespace pthPowerMixedSubringModel

end pthPowerMixedSubringModel

namespace pthPowerMixedSubring

variable {p : ℕ} [Fact p.Prime] {ι : Type z} [DecidableEq ι]
variable {σ : Type v} [Finite σ] {τ : Type w} [Finite τ]
variable (k : Type u) [Field k] [CharP k p]
variable (x : ι → k)

section Basis

variable [Algebra (ZMod p) k]

end Basis

section Basis

variable [Algebra (ZMod p) k]

end Basis

end pthPowerMixedSubring

end FieldExtension.PBasis
