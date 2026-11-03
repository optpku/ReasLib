/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FormalSystem.Concentration
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 77.12.6: in Situation 77.12.1, with `K` as in Lemma 77.12.2, the
closed subset `X_0 ⊂ |X|` of points lying over `Spec(A_n) ⊂ Spec(A)` is
contained in an open subspace `W ⊂ X` on which `H^i(K)|_W` vanishes for
`i ≠ 0`, the sheaf `ℱ = H^0(K)|_W` is of finite presentation, and
`ℱ n = ℱ ⊗_{𝒪_X} 𝒪_{X_n}` via the canonical stage comparison. -/

