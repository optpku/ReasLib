/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.TwoFibreProduct
import StacksCheckRecall

/-!
# Approximation of 2-fibre products of categories fibred in groupoids

If the approximation functor from complete local objects to formal objects is an
equivalence for `X`, `Y`, and `Z`, then it is an equivalence for the 2-fibre
product `X ×_Y Z`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.GroupoidsOver

/- Lemma 98.9.6: if `S` is a scheme and `p : X ⟶ Y`, `q : Z ⟶ Y` are 1-morphisms
of categories fibred in groupoids over `(Sch/S)_fppf`, and the approximation
functor is an equivalence for `X`, `Y`, and `Z`, then it is an equivalence for
the 2-fibre product `X ×_Y Z`. -/

end AlgebraicGeometry.GroupoidsOver
