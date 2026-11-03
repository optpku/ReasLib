/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.LocalizationAway
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ResidueField.PrimeFreeModel
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
import Mathlib.Tactic.CrossRefAttribute

/-!
# Recognizing perfect complexes from residue-field fibers

@stack 0BYP
@stack 068V
@stack 068W

This leaf owns the prime-local free-model and residue-field criteria for recognizing perfect
pseudo-coherent derived objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open scoped DerivedTensorWithAlgebra

universe u

-- Local instance justification (search instability): derived scalar extension is formed in the
-- standard t-structure on derived categories of modules.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

variable {R : Type u} [CommRing R]

local notation "DMod" => DerivedCategory (ModuleCat R)

end CategoryTheory
