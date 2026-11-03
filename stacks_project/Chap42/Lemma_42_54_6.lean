/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.CohenMacaulay

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

/- Lemma 42.54.6: in Situation 42.7.1, if `𝒩` is a rank-`r` virtual normal sheaf
for a closed subscheme `Z` of `X`, `Y ⟶ X` is locally of finite type, every
irreducible component of `Y` has `δ`-dimension `n`, `dim_δ(Z ×_X Y) ≤ n - r`,
and `O_{Y, ξ}` is Cohen–Macaulay at every point `ξ` of the fibre product with
`δ(ξ) = n - r`, then `c(Z ⟶ X, 𝒩) ∩ [Y]ₙ = [Z ×_X Y]_{n - r}` in
`CH_{n-r}(Z ×_X Y)`. -/

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
