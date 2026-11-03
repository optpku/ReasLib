/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.LocalizationAwaySplit
public import ReasLib.RingTheory.Spectrum.Prime.Localization.Away
import Mathlib.Tactic.CrossRefAttribute

/-!
# Three-term local splitting of pseudo-coherent complexes

@stack 0A1V

Surjectivity of the residue-field homology comparisons in two adjacent degrees produces a single
principal neighborhood on which the complex splits into its lower truncation, localized middle
homology, and perfect upper truncation.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open DerivedCategory.TStructure
open scoped DerivedTensorWithAlgebra

universe u

-- Local instance justification (search instability): all truncations use the standard
-- t-structure on the derived category of modules.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

variable {R : Type u} [CommRing R]
variable (𝔭 : PrimeSpectrum R)

local notation "κ" => 𝔭.asIdeal.ResidueField
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R)
local notation "Away" => LocalizedModule.Away

end CategoryTheory
