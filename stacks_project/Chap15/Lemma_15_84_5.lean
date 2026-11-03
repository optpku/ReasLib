/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Perfect
import Mathlib.RingTheory.FinitePresentation
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.84.5: relative perfectness under base change

@stack 0DHW

The reusable owner is `DerivedCategory.IsPerfectOver.tensorBaseChange`. It only assumes that
`R → A` is flat: the finite-presentation hypothesis in the source is part of the section setup,
but is unnecessary for preservation of relative perfectness.
-/

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

/- Lemma 15.84.5, Stacks `0DHW`: if `R → A` is flat and of finite presentation, `R → R'`
is a ring map, and `K : D(A)` is `R`-perfect, then
`K ⊗[A]^L[A ⊗[R] R']` is `R'`-perfect. -/

/- The canonical owner does not retain the redundant finite-presentation assumption. -/

/- The pushout form supports base-change rings presented independently of a tensor-product model. -/

/- The comparison-isomorphism form also applies to Tor-independent scalar-extension squares. -/

/- The two property-level scalar-extension results used by the owner. -/

end
