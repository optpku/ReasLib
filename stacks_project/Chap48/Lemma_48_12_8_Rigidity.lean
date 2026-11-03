/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing.Rigidity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Duality.Rigidity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.DerivedQCoh
open CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 48.12.8 (Rigidity) (1): for a proper flat morphism of finite presentation
`f : X ⟶ Y`, with `Y` quasi-compact and quasi-separated, `𝒪_X` is canonically
isomorphic to the diagonal right adjoint applied to the pullback of `ω_{X/Y}` along
the first projection `X ×[Y] X ⟶ X`. -/

/- Lemma 48.12.8 (Rigidity) (2): under the same hypotheses, `𝒪_X` is canonically
isomorphic to the diagonal right adjoint applied to the pullback of `ω_{X/Y}` along
the second projection `X ×[Y] X ⟶ X`. -/

/- Lemma 48.12.8 (Rigidity) (3): under the same hypotheses, `ω_{X/Y}` is canonically
isomorphic to the diagonal right adjoint applied to the derived tensor product of its
pullbacks along the two projections `X ×[Y] X ⟶ X`. -/

