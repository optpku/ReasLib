/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Infinitesimal
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

/- Lemma 38.28.8: let `A_lim` realize a sequential inverse system `A` as its limit,
where the transition maps are surjective with locally nilpotent kernels. A locally finite
type monomorphism `f : T ⟶ Spec A_lim.cone.pt` is an isomorphism if every finite-stage
spectrum factors through `f`. -/

