/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import ReasLib.RingTheory.Smooth.QuotientLift.Cover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Etale lifts of smooth maps to quotients

@stack 07M7

A map from a smooth algebra to a quotient lifts after an etale base change which leaves the
quotient unchanged.
-/

@[expose] public section

universe u v

namespace Algebra.Smooth.QuotientLift

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

end Algebra.Smooth.QuotientLift
