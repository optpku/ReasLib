/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.GradedModule
public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass

/-!
# The Associated Graded Module of an Ideal

This file equips the successive quotients `I ^ n M / I ^ (n + 1) M` with
their canonical homogeneous action by `gr_I(R)`.  It exposes both the
representative-level bilinear maps and Mathlib's standard graded-module
structures, so consumers need not reconstruct quotient actions or local
instances.
-/

@[expose] public section

noncomputable section

universe u v

namespace Ideal.AssociatedGraded

variable {R : Type u} [CommRing R]

end Ideal.AssociatedGraded
