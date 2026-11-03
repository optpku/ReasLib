/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Separated
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.4.17: let `S` be a scheme and let `X = lim_i X_i` be a directed limit of schemes
over `S` with affine transition morphisms. Assume `S` is quasi-separated, every `X_i` is
quasi-compact and quasi-separated, and the limit structure morphism `X ⟶ S` is separated. Then
the stage structure morphisms `X_i ⟶ S` are separated for all sufficiently large `i`. -/

