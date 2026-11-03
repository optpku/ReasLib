/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Separable.Generated.Kaehler
public import ReasLib.RingTheory.Kaehler.CharP
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Characteristic-`p` Kähler criterion for separable field extensions

This leaf records the characteristic-`p` separability criterion in terms of
the neutral prime-field Kähler base-change map.

@stack 031X
-/

@[expose] public section

universe u v

namespace Algebra.IsSeparableOver.CharP

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

end Algebra.IsSeparableOver.CharP
