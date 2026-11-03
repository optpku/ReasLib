/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.RelativeDimension
import StacksCheckRecall

open CategoryTheory Limits
open AlgebraicGeometry
open AlgebraicSpace

universe u

/- Lemma 70.6.14: in the notation and assumptions of Situation 70.6.1, let `d ≥ 0`.
If the limit base change of `f₀` has relative dimension ≤ `d` and `f₀` is locally
of finite type, then some stagewise base change `fᵢ` has relative dimension ≤ `d`
for a stage `i ≥ i₀`. -/

