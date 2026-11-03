/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.Commutation

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

universe u

/- Lemma 42.54.8: in Situation 42.7.1, if `X` is locally of finite type over `S`,
`i : Z ⟶ X` is a closed immersion with virtual normal sheaf `𝒩`, and `Y ⟶ X` is
locally of finite type, then every homogeneous class `c ∈ A^*(Y ⟶ X)` commutes with
the virtual-normal class `c(Z ⟶ X, 𝒩)` in the sense of Remark 42.33.6. -/

