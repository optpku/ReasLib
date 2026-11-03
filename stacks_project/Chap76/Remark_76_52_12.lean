/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RelativeExt.Representability

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived

noncomputable section

universe u

/- Remark 76.52.12 (1): the pseudo-coherent relative Ext representative also
satisfies derived duality over `Y` and after arbitrary cartesian base change. -/

/- Remark 76.52.12 (2): any two pseudo-coherent representatives of the relative Ext
functor are isomorphic in the derived category of modules on `Y`. -/

