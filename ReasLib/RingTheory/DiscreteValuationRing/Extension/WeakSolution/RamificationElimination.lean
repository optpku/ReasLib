/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ramification-elimination squares

This leaf owns the square of DVR extensions used to reduce weak, formal-smooth, and separable
solutions to extensions with separably closed residue fields.

@stack 09ET
-/

@[expose] public section

open IsLocalRing

universe u v w x uA vA wA xA

namespace DVR.RamificationElimination

section

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L] [IsFractionRing B L]
variable [IsScalarTower A B L] [IsScalarTower A K L]

-- Proof strategy: choose compatible strict henselizations of `A` and `B` by lifting the residue
-- field map through canonical separable closures; identify their fraction fields through the
-- zero-prime residue fields to obtain the algebraic and separable generic extensions.  Prove the
-- three descent fields by approximating a finite solution over the strict henselization at one
-- finite etale local stage and applying the 09ES composition/descent theorems.

end

end DVR.RamificationElimination
