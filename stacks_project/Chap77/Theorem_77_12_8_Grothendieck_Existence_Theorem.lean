/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FormalSystem.Algebraization
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

/- Theorem 77.12.8 (Grothendieck Existence Theorem): in Situation 77.12.1 there
exists a finitely presented 𝒪_X-module ℱ, flat over A, with support proper over A,
such that ℱ_n = ℱ ⊗_{𝒪_X} 𝒪_{X_n} for all n, encoded as the pullback isomorphism
`e n : (pullback (S.stageToSpace n)).obj ℱ ≅ S.moduleSheaf n`, compatibly with the
maps φ_n via the `pullbackCompIso`/`pullbackCongr` triangle against
`S.moduleTransitionIso n`. -/

