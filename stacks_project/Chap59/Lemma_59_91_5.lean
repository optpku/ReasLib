/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Proper

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/- Lemma 59.91.5: if `f : X ⟶ Y` is proper and `g : Y' ⟶ Y` is any morphism of
schemes, with `X'` cartesian over `Y` via projections `f'` and `g'`, then for any
sheaf of sets `F` on `X` étale the comparison
`g⁻¹ f_* F ⟶ f'_* (g')⁻¹ F` is an isomorphism. -/

end
