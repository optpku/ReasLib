/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.PurelyInseparable.OnePthRoot

/-!
# Purely inseparable tests for geometric reducedness

This leaf owns ring-side views of geometric reducedness detected by purely inseparable field
extensions.  The source-facing equivalences are represented here by atomic criteria, so later
field and scheme arguments can reuse the individual directions without depending on a bundled
TFAE wrapper.

@stack 030V
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.IsGeometricallyReduced

section

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]

namespace FinitePurelyInseparable

end FinitePurelyInseparable

namespace OnePthRoot

end OnePthRoot

namespace PerfectClosure

end PerfectClosure

end

end Algebra.IsGeometricallyReduced
