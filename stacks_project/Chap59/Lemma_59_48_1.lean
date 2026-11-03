/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Monomorphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Lemma 59.48.1: for a standard topology `τ` and a monomorphism of schemes
`f : X ⟶ Y`, the counit `f_big⁻¹ f_big,* 𝒜 ⟶ 𝒜` is invertible for every sheaf
`𝒜` on the big `τ`-site over `X`. -/

