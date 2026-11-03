/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Unramified.Basic
import StacksCheckRecall

/-! @stack 00UU -/

@[expose] public section

universe u v

namespace Algebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/- Lemma 10.151.2 (1): a ring map is unramified exactly when it is
formally unramified and of finite type. -/

/- Lemma 10.151.2 (2): a ring map is G-unramified exactly when it is
formally unramified and of finite presentation. -/

end Algebra
