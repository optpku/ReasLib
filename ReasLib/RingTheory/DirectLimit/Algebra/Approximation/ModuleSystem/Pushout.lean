/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.BaseChange
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Pushout.Core
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Source-oriented base change for directed module systems

The ring-level pushout theorem is owned by `Approximation.Pushout.Core`.
This leaf combines it with the generic module-system final base-change
equivalence, so finite-module specializations can reuse the same source-side
tensor equivalence without a second implementation.
-/

@[expose] public section

open scoped TensorProduct

universe u v x y

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation.ModuleSystem

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

/- The source-stage scalar action and the scalar towers below are induced by
the displayed comparison maps.  They are local because those maps are part of
the system data and are not globally canonical instances. -/

end Ring.DirectLimit.Algebra.Approximation.ModuleSystem
