/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Limit.Etale
import StacksCheckRecall

open CategoryTheory Limits
open AlgebraicGeometry

universe u

/- Lemma 32.8.10: in the notation and assumptions of Situation 32.8.1, if the limit base
change of `f₀` is étale and `f₀` is locally of finite presentation, then some stagewise
base change `fᵢ` is étale for a stage `i ≥ i₀`. -/

