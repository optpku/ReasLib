/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Descent
import StacksCheckRecall

/-!
# Spreading out a relative global complete intersection

@stack 00SU
-/

@[expose] public section

universe u

namespace Algebra

variable {R : Type u} [CommRing R]
variable {n c : ℕ} {f : Fin c → MvPolynomial (Fin n) R}
variable (h : IsRelativeGlobalCompleteIntersection R
  (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f)))

end Algebra
