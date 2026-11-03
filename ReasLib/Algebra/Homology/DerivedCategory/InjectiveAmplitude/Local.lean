/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude.Noetherian

@[expose] public section

/-!
# The residue-field criterion for finite injective dimension

@stack 0AVJ

For a local Noetherian ring, the ideal-quotient family collapses to the canonical residue field.
-/

noncomputable section

universe u

open CategoryTheory
open scoped DerivedExt

namespace CategoryTheory.DerivedCategory.HasFiniteInjectiveDimension

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end CategoryTheory.DerivedCategory.HasFiniteInjectiveDimension
