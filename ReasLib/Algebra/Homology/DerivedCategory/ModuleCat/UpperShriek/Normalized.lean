/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Upper shriek and normalized dualizing complexes

This module re-exports upper shriek and dualizing-complex imports together with the
definition of normalization over a Noetherian local ring. Normalization requires
the derived Hom from the residue field to the dualizing complex to recover the
residue field in degree zero. The module also exports localization of submodules
and localization at prime ideals.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

end CategoryTheory.ModuleCat.UpperShriek.Presentation
