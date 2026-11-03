/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.Proper
import StacksCheckRecall

open CategoryTheory Limits
open AlgebraicGeometry
open AlgebraicSpace

universe u

/- Lemma 70.6.13: in the notation and assumptions of Situation 70.6.1, if the limit base
change of `f₀` is proper and `f₀` is locally of finite type, then some stagewise
base change `fᵢ` is proper for a stage `i ≥ i₀`. -/

