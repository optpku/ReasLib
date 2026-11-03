/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Condition
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Remark 59.88.1: for `f : X ⟶ S`, the condition `BC(f, n, q₀)` requires that in
every pair of cartesian squares

`X' ⟶ X`, `X' ⟶ S' ⟶ S` and `Y ⟶ X'`, `Y ⟶ T ⟶ S'`,

the base-change map
`(f')⁻¹ R^q g_* F ⟶ R^q h_* e⁻¹ F` is an isomorphism for `q ≤ q₀` and every
abelian sheaf `F` on `Tₑₜ` annihilated by `n`. -/

end
