/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Standard.Family

/-!
# Normalized standard-smooth presentations

This leaf gives finite-coordinate normal forms for submersive presentations.
The coordinate-free finite-family owner is `Standard.Family`.
-/

@[expose] public section

noncomputable section

universe u v w t

namespace Algebra

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end Algebra
