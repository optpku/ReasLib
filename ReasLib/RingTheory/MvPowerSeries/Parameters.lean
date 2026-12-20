/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import ReasLib.RingTheory.Completion.CohenRing
public import ReasLib.RingTheory.RegularLocalRing.Parameters
import Mathlib.Tactic.CrossRefAttribute

/-!
# Power Series Coordinates from Regular Parameters

Regular systems of parameters define coordinate changes in finite-variable power series rings.
Over a field this is ordinary substitution.  Over a Cohen ring, evaluation uses the
maximal-ideal-adic topology on the coefficient ring.

@stack 07NM
-/

@[expose] public section

noncomputable section

open IsLocalRing
open scoped MvPowerSeries.WithPiTopology

universe u

namespace MvPowerSeries

section Field

variable {K : Type u} [Field K] {n : ℕ}

local notation "P" => MvPowerSeries (Fin n) K

end Field

section CohenRing

variable {Λ : Type u} [CommRing Λ] [IsCohenRing Λ] {n : ℕ}

local notation "P" => MvPowerSeries (Fin n) Λ

/-- Local instance justification (defeq pin): use the maximal-ideal-adic topology throughout the
Cohen-ring power series evaluation construction. -/
local instance cohenAdicTopology : TopologicalSpace Λ := Ideal.adicTopology (maximalIdeal Λ)

/-- Local instance justification (defeq pin): use the right uniformity associated to the chosen
maximal-ideal-adic additive topology. -/
local instance cohenAdicUniformSpace : UniformSpace Λ :=
  IsTopologicalAddGroup.rightUniformSpace Λ

/-- Local instance justification (defeq pin): take the maximal ideal as the distinguished ideal
for the selected adic topology. -/
local instance cohenAdicWithIdeal : WithIdeal Λ := ⟨maximalIdeal Λ⟩

end CohenRing

end MvPowerSeries
