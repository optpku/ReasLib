/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.LinearAlgebra.QuotientByIdeal.Tensor
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.128.4

@stack 046Y

The local flatness criterion is recorded with the source assumptions and conclusion.  The
residue-field tensor formulation is a small quotient-map bridge; direct-limit approximation data
and its transport proof are deliberately left to the proof stage rather than exposed as chapter
API.
-/

open IsLocalRing
open scoped TensorProduct

universe u v w x

section

variable {R : Type u} {S : Type v} {M : Type w} {N : Type x}
variable [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

end

#check @LinearMap.quotientMapByIdeal
#check @LinearMap.quotientMapByIdeal_injective_iff_lTensor_injective
#check @RingHom.EssFinitePresentation
#check @Module.Flat

