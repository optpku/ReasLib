/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.Cohomology.Comparison

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.RingedSpace AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Cohomology

noncomputable section

universe u

/- Remark 20.37.3: for K = Rlim K_n, cohomology presheaves sheafify to the actual cohomology
sheaves, the canonical inverse-limit comparisons commute, and every open has its Milnor sequence. -/

/- In general, the inverse limit of the cohomology sheaves is not the sheafification of the
inverse limit of the cohomology presheaves. -/

end
