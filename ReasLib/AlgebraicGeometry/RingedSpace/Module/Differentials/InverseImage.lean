/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.InverseImage
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.SiteSized
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse image of relative differentials on topological spaces

The construction is owned for arbitrary continuous functors of sites.  This file gives the
opens-site specialization for a continuous map of topological spaces.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite
open scoped RelativeDerivation

noncomputable section

universe u

namespace TopCat.Sheaf.RelativeDifferentials.InverseImage

variable {X Y : TopCat.{u}} {O₁ O₂ : X.Sheaf CommRingCat.{u}}

/-- The ring-sheaf structure map defining module inverse image along `f`. -/
abbrev structureMap (f : Y ⟶ X) (O : X.Sheaf CommRingCat.{u}) :=
  SheafOfModules.RingedSite.InverseImage.structureMap
    (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology Y)
    (Opens.map f) O

/-- Module pushforward along the inverse-image structure map is a right adjoint. -/
instance pushforwardIsRightAdjoint (f : Y ⟶ X) (O : X.Sheaf CommRingCat.{u}) :
    (SheafOfModules.pushforward.{u} (F := Opens.map f) (structureMap f O)).IsRightAdjoint :=
  SheafOfModules.SiteSized.pushforwardIsRightAdjoint (F := Opens.map f)
    (S := CategoryTheory.Sheaf.ringSheafOfComm (J := Opens.grothendieckTopology X) O)
    (R := CategoryTheory.Sheaf.ringSheafOfComm (J := Opens.grothendieckTopology Y)
      ((TopCat.Sheaf.pullback CommRingCat.{u} f).obj O))
    (structureMap f O)

/-- The canonical comparison from the inverse image of relative differentials to the relative
differentials of the inverse-image ring map. -/
@[stacks 08RR "opens-site inverse-image differential comparison"]
noncomputable abbrev comparison (f : Y ⟶ X) (φ : O₁ ⟶ O₂) :
    (SheafOfModules.pullback (structureMap f O₂)).obj
        (TopCat.Sheaf.relativeDifferentials φ) ⟶
      TopCat.Sheaf.relativeDifferentials
        ((TopCat.Sheaf.pullback CommRingCat.{u} f).map φ) :=
  SheafOfModules.RingedSite.RelativeDifferentials.comparison
    (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology Y)
    (Opens.map f) φ

/-- The named inverse of the opens-site inverse-image relative-differentials comparison. -/
@[stacks 08RR "opens-site inverse-image differential comparison inverse"]
noncomputable abbrev comparisonInv (f : Y ⟶ X) (φ : O₁ ⟶ O₂) :
    TopCat.Sheaf.relativeDifferentials
        ((TopCat.Sheaf.pullback CommRingCat.{u} f).map φ) ⟶
      (SheafOfModules.pullback (structureMap f O₂)).obj
        (TopCat.Sheaf.relativeDifferentials φ) :=
  SheafOfModules.RingedSite.RelativeDifferentials.comparisonInv
    (J := Opens.grothendieckTopology X) (K := Opens.grothendieckTopology Y)
    (Opens.map f) φ

end TopCat.Sheaf.RelativeDifferentials.InverseImage
