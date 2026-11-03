/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Basic
import StacksCheckRecall

@[expose] public section

universe t uC vC uF vF

open CategoryTheory Opposite

/- 35.4.14.1: The three comparison isomorphisms `D.iso` represent the base changes
`θ ⊗ δ₂⁰`, `θ ⊗ δ₂²`, and `θ ⊗ δ₂¹`. The theorem `iso_trans` says that
the comparison through `δ₂⁰` followed by the comparison through `δ₂²` equals
the comparison through `δ₂¹`.
-/

