/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FinitePresentation.Exact
import StacksCheckRecall

@[expose] public section

universe u v

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/- Definition 111.2.8: an `R`-module `M` is of finite presentation over `R` when it is
`Module.FinitePresentation`, equivalently isomorphic to the cokernel of a map of finite
free modules `(Fin n → R) →ₗ[R] (Fin m → R)`. -/

#check (Module.FinitePresentation R M : Prop)
