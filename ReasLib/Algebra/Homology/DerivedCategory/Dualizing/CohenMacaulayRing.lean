/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.CohenMacaulayRing
public import ReasLib.RingTheory.CohenMacaulay.Ring

/-!
# Dualizing complexes and Cohen-Macaulay rings

This module re-exports localization and extension of scalars for dualizing complexes,
together with the local theory of normalized dualizing complexes and dualizing modules.
It also re-exports the Cohen-Macaulay ring condition, which for a Noetherian ring requires
that depth equal Krull dimension at every prime localization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex

end
