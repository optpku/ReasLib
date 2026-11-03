/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.LimitTopology
public import ReasLib.RingTheory.Topology.Adic.Complete
public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import ReasLib.RingTheory.Topology.Adic.Weakly

@[expose] public section

noncomputable section

universe u

namespace AdicCompletion

namespace WithLimitTopology

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The kernel of evaluation at the quotient by the `(n + 1)`st power. -/
def evalKernel (n : ℕ) : Ideal (WithLimitTopology I) :=
  RingHom.ker (AdicCompletion.evalₐ I (n + 1)).toRingHom

end WithLimitTopology

end AdicCompletion
