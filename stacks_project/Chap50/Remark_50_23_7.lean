/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import stacks_project.Chap50.Remark_50_23_7_Cohomology

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived
open SheafOfModules.RingedSite.ExteriorPower
open scoped AlgebraicGeometry

universe u

/- Remark 50.23.7 (1): smoothness of `X ⟶ S` and Koszul regularity of `Z ⟶ X`
give the required lower bound on supported derived local cohomology. -/

/- Remark 50.23.7 (2): the cohomological Gysin morphism
`H^q(Z, Ω^p_{Z/S}) ⟶ H^(q+c)(X, Ω^(p+c)_{X/S})`. -/

