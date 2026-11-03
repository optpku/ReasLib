/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Ascent and descent of weak solutions

This module owns the four tower clauses of Lemma 15.116.4.  The chapter entry is a thin,
source-traceable recall; downstream developments can import this file directly.

@stack 09ES
-/

open FieldExtension.TensorProduct

universe u v w x y z t

section

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
variable [IsExtensionOfDiscreteValuationRings A B]
variable [IsExtensionOfDiscreteValuationRings B C]
variable [IsExtensionOfDiscreteValuationRings A C]
variable {K : Type x} {L : Type y} {M : Type z} {K1 : Type t}
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L] [IsFractionRing B L]
variable [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field M] [Algebra A M] [Algebra B M] [Algebra C M] [Algebra K M] [Algebra L M]
variable [IsFractionRing C M]
variable [IsScalarTower A C M] [IsScalarTower A K M]
variable [IsScalarTower B C M] [IsScalarTower B L M]
variable [Field K1] [Algebra A K1] [Algebra K K1] [IsScalarTower A K K1]
variable [FiniteDimensional K K1]

-- Proof strategy: for a branch `p ⊂ q` of the intermediate normalization, use lying over to
-- choose a maximal branch `r` of the top normalization above `q`; identify the localized maps as
-- the tower `(A₁)_p ⟶ (B₁)_q ⟶ (C₁)_r`, then descend ramification index one from
-- `hK1.branch_spec` by multiplicativity of ramification indices.

-- Proof strategy: choose the same lifted branch chain `p ⊂ q ⊂ r`; use the adic formal-smooth
-- characterization by weak unramifiedness and separable residue fields, descend both conditions
-- from the composite localized map, and conclude with `IsSolutionFor.iff_forall_ideals`.

-- Proof strategy: contract a chosen top branch `r` to a maximal intermediate branch `q`, then to
-- its coordinate `m : MaximalSpectrum (reduced K L K1)` under the finite-product decomposition.
-- Apply `hAB` on `p ⊂ q`, transport `hBC m` to `q ⊂ r`, and compose the two localized weakly
-- unramified maps by ramification-index multiplicativity.

-- Proof strategy: use the same branch contraction and factor-coordinate transport as in the weak
-- theorem; obtain formal smoothness on `p ⊂ q` from `hAB` and on `q ⊂ r` from `hBC m`, then
-- compose weak ramification and residue-field separability through the localized DVR tower.

end
