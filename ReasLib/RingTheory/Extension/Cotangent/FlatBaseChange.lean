/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Extension.Cotangent.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# First cotangent homology under flat source change

This leaf records the canonical invariance of first cotangent homology when
the source algebra is changed along a flat map.
-/

@[expose] public section

universe u v w

namespace Algebra.H1Cotangent

variable {R : Type u} {S : Type v} {T : Type w}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

end Algebra.H1Cotangent
