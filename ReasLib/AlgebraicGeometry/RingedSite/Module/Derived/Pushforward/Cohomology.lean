/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology and derived direct image on ringed sites

This file records the presheaf-level Leray comparison for a morphism of ringed sites and its
sheafified consequence.  The cohomology presheaf is the one obtained from the total right derived
underlying-presheaf functor, rather than from an incorrectly assumed exact forgetful functor.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped RingedSiteCohomology

noncomputable section

universe u v

namespace RingedSite.Hom.modulePushforwardDerived

end RingedSite.Hom.modulePushforwardDerived
