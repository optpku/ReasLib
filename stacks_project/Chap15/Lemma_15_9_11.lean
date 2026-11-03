/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.FiniteProjectiveLift
import StacksCheckRecall

/-!
# Lemma 15.9.11

@stack 07M5
-/

@[expose] public section

universe u v

namespace Algebra

variable {A : Type u} [CommRing A]
variable (I : Ideal A)
variable {Pbar : Type v} [AddCommGroup Pbar] [Module (A ⧸ I) Pbar]

-- Lemma 15.9.11 (07M5): a finite projective module over `A ⧸ I` lifts etale-locally over `A`.

end Algebra
