/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.FormalReesModule
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.CoherentFormalModules
open AlgebraicGeometry.Scheme.Modules
open scoped BigOperators

universe u

/- Lemma 52.4.4: after increasing the exponent and restricting the coefficient maps, a coherent
formal module on a Noetherian scheme has a unique graded polynomial lift of its inverse limit,
whose evaluation at the generators is the canonical inclusion into the ordinary Rees module. -/

