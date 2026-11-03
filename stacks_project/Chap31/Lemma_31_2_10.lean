/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Injectivity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 31.2.10: let `X` be a locally Noetherian scheme and let `φ : ℱ ⟶ 𝒢` be a morphism of
quasicoherent `𝒪_X`-modules. If, for every point `x : X`, either the stalk map of `φ` at `x` is
injective or `x` is not an associated point of `ℱ`, then `φ` is a monomorphism. -/

