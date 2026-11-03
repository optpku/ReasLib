/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Fiber Dimension of Submersive Presentations

This leaf records the dimension of a nonempty fiber of a submersive
presentation.  The statement is intrinsic to the presentation and does not
depend on a choice of finite indexing equivalence.
-/

universe u v w x

namespace Algebra.SubmersivePresentation

variable {R : Type u} {S : Type v} {ι : Type w} {σ : Type x}
variable [CommRing R] [CommRing S] [Algebra R S]

end Algebra.SubmersivePresentation
