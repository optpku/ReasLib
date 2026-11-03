/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RelativeCycle.ClosedSubscheme

/-!
# Effective relative cycles from closed subschemes over a geometrically unibranch base
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Scheme.Hom TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/- Remark 62.8.9: if `f : X ⟶ S` is of finite type, `S` is Noetherian and
geometrically unibranch, `r ≥ 0`, and a closed subscheme `Z ⊂ X` has
`Z ⟶ S` of relative dimension `≤ r`, then for all sufficiently divisible
integers `n ≥ 1` there exists a unique effective relative `r`-cycle `α` on
`X / S` such that `α η = n • [Z_η]_r` for every generic point `η` of `S`.
This is a reformulation of Theorem 3.4.2 of Suslin–Voevodsky. -/

end AlgebraicGeometry.RelativeCycle
