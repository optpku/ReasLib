/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Stalk
public import stacks_project.Chap66.Definition_66_22_2_EtaleLocalRing

/-!
# Module-valued étale stalks of algebraic spaces

The stalk of an `𝒪_X`-module at a geometric point, as a module over the étale local ring
`𝒪_{X, xbar}`, is the site-point module fiber of the small étale ringed site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint

noncomputable section

universe u

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

