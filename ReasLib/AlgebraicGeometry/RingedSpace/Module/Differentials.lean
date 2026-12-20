/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials

/-!
# Relative differentials on topological spaces

This file is the stable geometric import path for relative differentials.  The actual construction
and universal property live at the site-generic layer in
`SheafOfModules.RingedSite`; the declarations below specialize that API to the opens site of a
topological space.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open AlgebraicGeometry
open scoped RelativeDerivation

noncomputable section

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {O₁ O₂ : X.Sheaf CommRingCat.{u}}

/-- The opens-site view of the site-generic relative-differentials sheaf. -/
@[stacks 08RP "opens-site specialization"]
abbrev relativeDifferentials (φ : O₁ ⟶ O₂) : SheafOfModules (ringSheafOfComm O₂) :=
  SheafOfModules.RingedSite.relativeDifferentials
    (J := Opens.grothendieckTopology X) φ

/-- The opens-site view of the universal relative derivation. -/
@[stacks 08RP "opens-site universal derivation"]
abbrev relativeDifferential (φ : O₁ ⟶ O₂) :
    SheafOfModules.RelativeDerivation
      (J := Opens.grothendieckTopology X) φ (relativeDifferentials φ) :=
  SheafOfModules.RingedSite.relativeDifferential
    (J := Opens.grothendieckTopology X) φ

/-- The opens-site view of the morphism represented by a relative derivation. -/
@[stacks 08RM "opens-site desc"]
abbrev relativeDifferentialDesc (φ : O₁ ⟶ O₂)
    {F : SheafOfModules (ringSheafOfComm O₂)}
    (D : SheafOfModules.RelativeDerivation
      (J := Opens.grothendieckTopology X) φ F) :
    relativeDifferentials φ ⟶ F :=
  SheafOfModules.RingedSite.relativeDifferentialDesc
    (J := Opens.grothendieckTopology X) φ D

namespace RelativeDifferentials

end RelativeDifferentials

end TopCat.Sheaf

@[inherit_doc TopCat.Sheaf.relativeDifferentials]
scoped[AlgebraicGeometry] notation:max "Ω(" φ ")" =>
  TopCat.Sheaf.relativeDifferentials φ
