/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local splitting of pseudo-coherent complexes

@stack 0A1U

Surjectivity of the residue-field homology comparison lets one shrink to a principal
neighborhood on which the upper truncation is perfect with the expected lower Tor-amplitude
bound.  The canonical truncation triangle then has a unique compatible biproduct splitting.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open DerivedCategory.TStructure
open scoped DerivedTensorWithAlgebra

universe u

-- Local instance justification (search instability): the truncation functors in this theorem
-- are those of the standard t-structure on the derived category of modules.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

variable {R : Type u} [CommRing R]
variable (𝔭 : PrimeSpectrum R)

local notation "κ" => 𝔭.asIdeal.ResidueField

end CategoryTheory
