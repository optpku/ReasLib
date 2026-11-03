/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Open
import StacksCheckRecall

open AlgebraicGeometry

universe u

/- Lemma 29.25.11: let `f : X ⟶ Y` be a morphism of schemes and let `ℱ` be a
quasi-coherent `𝒪_X`-module. If `f` is locally of finite presentation, `ℱ` is of finite type,
`moduleSupport ℱ = Set.univ`, and `ℱ` is flat over `Y`, then `f` is universally open. -/

