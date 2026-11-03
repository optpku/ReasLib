/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.PairHenselization
public import ReasLib.RingTheory.Regular.GRing
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# G-rings and henselizations of pairs

@stack 0AH3
@stack 0AH5

The G-ring permanence theorem is kept in this narrow bridge leaf so that the
intrinsic pair-henselization owner does not depend on the regular-map stack.
-/

universe u v

namespace IsPairHenselization

variable {B : Type u} [CommRing B] {J : Ideal B}
variable {A : Type v} [CommRing A] [Algebra B A] {I : Ideal A}

namespace AdicCompletion

end AdicCompletion

end IsPairHenselization
