/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.Flat
import StacksCheckRecall

open CategoryTheory Limits
open AlgebraicGeometry
open AlgebraicSpace

universe u

/- Lemma 70.6.12 (1): in the notation and assumptions of Situation 70.6.1, let `F₀` be a
quasi-coherent module of finite presentation on `X₀`, write `Fᵢ` and `F` for its pullbacks
along `stageSourceMap` and `limitSourceMap`, and assume `f₀` is locally of finite
presentation. If `F` is flat over `Y`, then `Fᵢ` is flat over `Yᵢ` for some stage `i ≥ i₀`. -/

/- Lemma 70.6.12 (2): in the notation and assumptions of Situation 70.6.1, if the limit
base change of `f₀` is flat and `f₀` is locally of finite presentation, then some
stagewise base change `fᵢ` is flat for a stage `i ≥ i₀`. -/

