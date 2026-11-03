/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.LocalizationAwaySplit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gap splitting after principal localization

@stack 068U

Vanishing of one residue-field homology group is the gap specialization of the local splitting
criterion.  After shrinking to a principal neighborhood, the localized complex splits across
that degree and its upper term is perfect with the expected lower Tor-amplitude bound.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open DerivedCategory.TStructure
open scoped DerivedTensorWithAlgebra

universe u

-- Local instance justification (search instability): the source decomposition uses the
-- standard t-structure on the derived category of modules.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

variable {R : Type u} [CommRing R]
variable (𝔭 : PrimeSpectrum R)

local notation "κ" => 𝔭.asIdeal.ResidueField
local notation "Hκ" => DerivedCategory.homologyFunctor (ModuleCat κ)

end CategoryTheory
