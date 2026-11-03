/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Limit.ProperSupport
import StacksCheckRecall

open CategoryTheory Limits
open AlgebraicGeometry
open AlgebraicSpace

universe u

/- Lemma 70.12.3: in the notation and assumptions of Situation 70.6.1, let `F₀` be a
quasi-coherent finite-type module on `X₀`, write `F` and `Fᵢ` for its pullbacks to `X`
and `Xᵢ`, and assume `f₀` is locally of finite type. If the scheme-theoretic support of
`F` is proper over `Y`, then the scheme-theoretic support of `Fᵢ` is proper over `Yᵢ`
for some stage `i ≥ i₀`. -/

