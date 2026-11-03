/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.QuasiRegular
public import ReasLib.RingTheory.Sequence.QuasiRegular.Basic

/-!
# Comparison of Quasi-Regularity Presentations

The canonical predicate `RingTheory.Sequence.IsQuasiRegularSequence` is the
module-valued comparison map specialized to `M = R`. The quotient-Rees map
`RingTheory.Sequence.QuasiRegular.sequenceAssociatedGradedMap` has a different
concrete carrier; this leaf characterizes quasi-regularity through it.
-/

@[expose] public section

universe u

namespace RingTheory.Sequence.IsQuasiRegularSequence

variable {R : Type u} [CommRing R]

end RingTheory.Sequence.IsQuasiRegularSequence
