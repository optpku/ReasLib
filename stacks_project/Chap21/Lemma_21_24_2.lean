/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Limit.ComplexComparison
import StacksCheckRecall

@[expose] public section

/-
Lemma 21.24.2 (08CT): for a sequential inverse system `F` of complexes of modules on a ringed
site, basiswise vanishing of the three relevant `R¹ lim` terms makes the cohomology comparison
`H^m(lim F) ⟶ lim H^m(F)` an isomorphism.  If the degree-`m` cohomology towers are eventually
constant from `n₀`, the projection `lim H^m(F) ⟶ H^m(F.obj (op n₀))` is also an isomorphism.

The reusable maps and theorem bundle are owned by
`RingedSite.Hom.ModuleSections.Limit`; the longer names below are compatibility entries for older
chapter consumers.
-/

