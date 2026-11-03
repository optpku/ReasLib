/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor.Resolution
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 57.9.1: for finite-type schemes over a Noetherian ring with the resolution
property, every coherent module on their fiber product admits an epimorphism from an
external tensor product of finite locally free modules. -/

