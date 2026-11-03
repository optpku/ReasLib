/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 48.12.7 (1): the relative dualizing complex of a proper flat morphism of finite
presentation over a quasi-compact quasi-separated scheme is perfect relative to the base. -/

/- Lemma 48.12.7 (2): the derived pushforward of the relative dualizing complex has
zero cohomology sheaves in every positive degree. -/

/- Lemma 48.12.7 (3): the canonical homothety from the tensor unit to the derived
endomorphism object of the relative dualizing complex is invertible. -/

