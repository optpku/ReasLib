/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.RightAdjoint
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 48.20.8: if `f : X ⟶ Y` is proper between schemes of finite type over a
Noetherian scheme `S`, then any right adjoint to derived quasicoherent pushforward sends a
dualizing complex on `Y` normalized relative to `ωS` to the similarly normalized complex on
`X`, up to canonical isomorphism. -/

