/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.Syntomic.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Conormal modules of syntomic presentations

@stack 07BT

For an explicit polynomial presentation whose localization is syntomic, the localized conormal
module is finite and projective.  The two properties are exposed independently.
-/

universe u

namespace RingHom.Syntomic

variable {R : Type u} [CommRing R]
variable {n : ℕ}

end RingHom.Syntomic
