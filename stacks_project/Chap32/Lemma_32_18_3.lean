/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.RelativeDimension.MorphismBaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 32.18.3: in the notation and assumptions of Situation 32.8.1, let `d ≥ 0`. If the
limit base change of `f₀` has relative dimension at most `d`, and `f₀` is locally of finite type,
then some stagewise base change has relative dimension at most `d`. -/

