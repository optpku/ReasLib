/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.RegularVanishing
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 57.9.4 (1): on a regular Noetherian scheme of dimension `d`, every
degree-`n` extension class between coherent modules is zero when `d < n`. -/

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.ModuleDerived

/- Lemma 57.9.4 (2): on a regular Noetherian scheme of dimension `d`, every
morphism `K ⟶ L` between bounded coherent complexes is zero when the cohomology of
`K` vanishes below `a + d` and the cohomology of `L` vanishes from `a` onward. -/

end AlgebraicGeometry.Scheme.ModuleDerived
