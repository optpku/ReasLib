/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Graph
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Over

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules 

noncomputable section

universe u

open AlgebraicGeometry.ChowGroup

/- The graph Gysin action on total Chow homology. -/

