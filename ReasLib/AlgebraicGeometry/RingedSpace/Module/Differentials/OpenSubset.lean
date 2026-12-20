/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.InverseImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of relative differentials to open subsets

Restriction to an open subset is inverse image along its inclusion. This file provides the
open-subset specialization of the canonical inverse-image comparison for relative differentials.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace TopCat.Sheaf.RelativeDifferentials.OpenSubset

variable {X : TopCat.{u}} (U : Opens X)
variable {O₁ O₂ : X.Sheaf CommRingCat.{u}}

/-- The canonical comparison from the restriction of relative differentials to the relative
differentials of the restricted ring-sheaf morphism. -/
noncomputable abbrev comparison (φ : O₁ ⟶ O₂) :
    (SheafOfModules.pullback
      (InverseImage.structureMap U.inclusion' O₂)).obj
        (TopCat.Sheaf.relativeDifferentials φ) ⟶
      TopCat.Sheaf.relativeDifferentials
        ((TopCat.Sheaf.pullback CommRingCat.{u} U.inclusion').map φ) :=
  InverseImage.comparison U.inclusion' φ

end TopCat.Sheaf.RelativeDifferentials.OpenSubset
