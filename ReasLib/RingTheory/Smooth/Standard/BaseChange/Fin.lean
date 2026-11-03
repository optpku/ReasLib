/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Standard.BaseChange.Selected
public import ReasLib.RingTheory.Smooth.Standard.Element.Fin
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for finite-coordinate standard data

This leaf specializes base change to the source-facing `Fin`-indexed
presentation predicates.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.Presentation

variable {R : Type u} {A : Type v} {R' : Type w}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']
variable {n m : ℕ}

end Algebra.Presentation
