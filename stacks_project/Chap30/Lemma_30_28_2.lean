/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.FiniteAlgebraization

/-!
# Algebraization of a finite formal scheme over a proper first stage

A cartesian successor ladder of finite morphisms into the adic stages of a
separated finite type morphism over a complete Noetherian affine base, with
proper first stage over `S_1`, algebraizes to a finite morphism that is proper
over the base.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

/- Lemma 30.28.2: the compatible finite adic tower algebraizes to a finite
morphism proper over the complete Noetherian base. The projection compatibility
recovers the identifications over each `X_n` from the canonical pullback stages. -/

