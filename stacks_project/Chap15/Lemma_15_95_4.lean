/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Cohomology
import StacksCheckRecall

/-!
# Cohomology of derived completion over a Noetherian ring

@stack 0A06
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

-- Local instance justification (search instability): expose the standard
-- derived localization only while spelling the cohomology comparison types.
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

local notation "DMod" => DerivedCategory (ModuleCat A)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat A)

/- Lemma 15.95.4: when every cohomology module of `K` is finite, `H^n(K^∧)` is canonically the
ordinary adic completion of `H^n(K)`. -/

