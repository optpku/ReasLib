/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Finite
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.4.19: let `S` be a scheme and let `X = lim_i X_i` be a directed limit of schemes
over `S` with finite transition morphisms. Assume `S` and every `X_i` are quasi-compact and
quasi-separated, every `X_i ⟶ S` is locally of finite type, and the limit morphism `X ⟶ S` is
integral. Then `X_i ⟶ S` is finite for all sufficiently large `i`. -/

