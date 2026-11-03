/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyEtale.UniversalFirstOrder
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.8.6: formal étaleness is equivalent to formal unramifiedness together
with triviality of a universal first-order thickening, to formal unramifiedness together
with vanishing conormal sheaf, and to simultaneous vanishing of relative differentials
and the conormal sheaf. -/

