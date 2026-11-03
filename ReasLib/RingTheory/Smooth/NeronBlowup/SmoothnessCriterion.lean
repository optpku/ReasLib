/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.ConormalBaseChange
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification
public import ReasLib.RingTheory.Smooth.AtPrime.Fiber
public import ReasLib.RingTheory.Smooth.DVRFactorization

/-!
# A smoothness criterion at the closed center of a DVR factorization

The reusable core is phrased using the Kähler module after base change to the
target DVR.  A source-facing companion consumes the conormal cokernel of any
surjective smooth presentation.
-/

@[expose] public section

noncomputable section

open Ideal IsLocalRing
open scoped TensorProduct

universe u v w x

namespace Algebra.DVR.Factorization.ClosedCenter

variable {R : Type u} {L : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
variable [Algebra R L] [IsExtensionOfDiscreteValuationRings R L]
variable [IsExtensionOfDiscreteValuationRings.WeaklyUnramified R L]

end Algebra.DVR.Factorization.ClosedCenter
