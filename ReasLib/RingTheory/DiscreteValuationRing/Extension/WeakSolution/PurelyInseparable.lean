/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution.WeaklyUnramifiedBaseChange
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.TotalRamification
public import ReasLib.RingTheory.Normal.Nagata
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Purely inseparable ramification elimination

The source statement for Lemma 15.116.9 mentions the two field tensor products and the adjacent
maps of their integral closures explicitly.  `SourceTower` keeps those exact carriers, their DVR
structures, and both canonical weakly unramified maps visible at the API boundary.

@stack 09EY
-/

open scoped TensorProduct
open Ideal IsLocalRing
open IsExtensionOfDiscreteValuationRings
open DVR.Field

universe u v w x y z t

namespace IsWeakSolutionFor

section Elimination

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [NagataRing B]
variable [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
variable [IsExtensionOfDiscreteValuationRings A B]
variable [IsExtensionOfDiscreteValuationRings B C]
variable {K : Type x} {L : Type y} {M : Type z}
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L]
variable [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field M] [Algebra A M] [Algebra B M] [Algebra C M] [Algebra K M] [Algebra L M]
variable [IsFractionRing C M] [IsScalarTower A B M] [IsScalarTower A C M]
variable [IsScalarTower A K M] [IsScalarTower B C M] [IsScalarTower B L M]
variable [IsScalarTower K L M]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

-- Proof strategy: compare the chosen fraction fields `L ⊆ M` with the canonical fraction rings
-- of `B ⊆ C` and use pure inseparability plus `hLM` to show that the ramification index of
-- `B ⊆ C` is `1` or `p`.  In the first case, multiply ramification indices in the tower and use
-- `hAB`.  In the second case, choose a uniformizer of `C`, write its `p`th power as a unit times
-- `π`, and split at the first coefficient that is not a residue `p`th power.  The power branch
-- gives the displayed generator; the other branch combines the prescribed extension from 09EW,
-- the Kummer normalization from 09EX, and the weakly-unramified base-change API to construct the
-- stated `SourceTower`.

-- Proof strategy: apply `ramificationElimination` and identify the existing composite
-- `IsExtensionOfDiscreteValuationRings A C` instance with `of_tower A B C` by proof irrelevance;
-- all three alternatives and the `SourceTower` data are otherwise unchanged.

end Elimination

end IsWeakSolutionFor

end
