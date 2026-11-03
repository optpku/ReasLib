/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

noncomputable section

universe u v

namespace CochainDGAlgebra.RegularModule

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)
variable  (k : ℤ)

/- Lemma 22.16.2 (1) (09K1): closed morphisms from the shifted regular module `A[k]` to
`M` are canonically and `R`-linearly the cycles of `M` in degree `-k`. -/

/- Lemma 22.16.2 (2) (09K1): homotopy classes from the shifted regular module `A[k]` to
`M` are canonically and `R`-linearly the homology classes of `M` in degree `-k`. -/

/- The forward maps are evaluation on the shifted unit, and are natural in `M`. -/

/- The underlying set equivalences remain available as compatibility companions. -/

/- The underlying-complex construction is exposed functorially and faithfully. -/

/- Degreewise homology is obtained by composing the forgetful functor with mathlib homology. -/

end CochainDGAlgebra.RegularModule
