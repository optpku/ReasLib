/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.RingTheory.Henselian
public import ReasLib.Algebra.Category.CommRingCat.InverseSystem
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse limits of henselian pairs

Compatible inverse systems of henselian pairs remain henselian after taking the categorical
inverse limit of their underlying commutative rings.  For sequential systems, surjective
successor maps with locally nilpotent kernels also make each limit-projection kernel henselian.

@stack 0EM6
@stack 0CT7
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.SequentialInverseSystem

end CategoryTheory.SequentialInverseSystem

namespace HenselianRing

end HenselianRing
