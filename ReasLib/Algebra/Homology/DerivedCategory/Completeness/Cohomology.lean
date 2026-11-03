/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.RingTheory.AdicCompletion.CompleteTarget
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of derived completion over a Noetherian ring

When every cohomology module of a derived object is finite, the cohomology of its derived
completion is canonically the ordinary adic completion of its cohomology.

@stack 0A06
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

-- Local instance justification (search instability): expose the standard derived localization
-- only while constructing the cohomology comparison in this file.
attribute [local instance] HasDerivedCategory.standard

namespace DerivedCategory.DerivedCompletion.Cohomology

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

-- Local declaration justification (source-local notation): abbreviate the fixed module-derived
-- category used by this cohomology comparison without changing the public owner namespace.
local notation "DMod" => DerivedCategory (ModuleCat A)
-- Local declaration justification (source-local notation): abbreviate the selected homology
-- functor in the retained source-facing degree statements.
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat A)

-- Proof strategy: use the completion Milnor sequence and Noetherian Artin-Rees to identify
-- the target with the inverse limit of its finite ideal-power quotients.

-- Proof strategy: unfold `comparison` and apply the defining equation of
-- `AdicCompletion.mapToComplete` for the installed complete target.

-- Proof strategy: compare both sides modulo every power of `I` using finite cohomology and
-- Artin-Rees, then invoke completeness and separatedness to conclude that the comparison is an iso.

end DerivedCategory.DerivedCompletion.Cohomology
