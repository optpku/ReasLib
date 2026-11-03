/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingModule

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Example 48.22.1: let `A` be a local Noetherian ring, let
`f : X ⟶ Spec (CommRingCat.of A)` be proper. For a normalized `ωA`, the derived
quasicoherent pushforward has a genuine right adjoint `a`; the canonical affine tilde
of `ωA` is sent by `a` to a dualizing complex whose degree `-d` cohomology is a
dualizing module. -/

