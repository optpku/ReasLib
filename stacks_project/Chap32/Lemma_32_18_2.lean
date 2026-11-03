/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.QuasiFinite
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 32.18.2: in the notation and assumptions of Situation 32.8.1, if the limit base change
of `f₀` is quasi-finite and `f₀` is locally of finite type, then some stagewise base change is
quasi-finite at a stage `i ≥ i0`. -/

