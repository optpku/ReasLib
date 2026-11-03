/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.LocalizationAway.Module
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.Algebra.Module.LocalizedModule.Away
public import ReasLib.RingTheory.AdicCompletion.IdealGenerators
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic completeness and derived completeness

This leaf owns the module-level comparison between ordinary adic completeness and derived
completeness.  The forward implication is valid for every ideal; the converse retains the finite
generation needed for surjectivity of the ordinary completion map.

@stack 091R
@stack 0EEU
-/

@[expose] public section

noncomputable section

universe u v

namespace ModuleCat

variable {A : Type u} [CommRing A]
variable {I : Ideal A} (M : ModuleCat.{max u v, u} A)

-- Proof strategy: for every `f ∈ I`, use ordinary completeness to show the localization-away
-- tensor tower vanishes, then apply the localization-away characterization of derived completeness.

-- Proof strategy: choose finite generators for `I`, use derived completeness to kill the
-- corresponding Cech obstruction, and identify the resulting inverse-limit map with `AdicCompletion.of`.

end ModuleCat

namespace DerivedCategory.DerivedCompletion.Adic

open CategoryTheory
open scoped TensorProduct

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

local notation "DMod" => DerivedCategory (ModuleCat A)

/- The ordinary completion object is the target of the universal map from derived completion. -/

-- Proof strategy: apply `ModuleCat.isDerivedCompleteWithRespectTo_of_isAdicComplete` to the
-- canonical completeness instance of `AdicCompletion I M`.

/- The comparison is concrete: its map is the universal lift of the ordinary completion map. -/

-- Proof strategy: flatness identifies every ideal-power quotient tensor stage with the
-- ordinary quotient of `M ⊗ N`; finite generation and Artin-Rees identify the derived limit
-- with its ordinary adic completion.

-- Proof strategy: specialize `comparison_isIso_of_finite_tensor_flat` to the flat localization
-- module and use the canonical localized-module tensor equivalence.

-- Proof strategy: unfold `comparison` and use the defining factorization equation of
-- `DerivedCategory.DerivedCompletion.lift`.

end DerivedCategory.DerivedCompletion.Adic
