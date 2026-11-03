/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Standard.Linear

/-!
# Finite families in standard-smooth presentations

This leaf records the coordinate-free statement that a finite family can be
included among the distinguished variables of a submersive presentation.
Coordinate normalization belongs in `Standard.Normalized`.
-/

@[expose] public section

noncomputable section

universe u v w

namespace Algebra

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end Algebra
