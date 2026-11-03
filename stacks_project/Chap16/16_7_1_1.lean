/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Smooth.Standard.Presentation.BaseRing

@[expose] public section

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/- Lemma 16.7.1.1 (tag 07CS): one finite presentation and one initial relation
segment satisfy both the Jacobian expansion and the base-ring tail condition. -/

/- The intrinsic tail condition is equivalent to the literal base-ring equation. -/

