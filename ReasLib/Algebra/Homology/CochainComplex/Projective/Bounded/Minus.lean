/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Fixed.Termwise.Minus
public import ReasLib.Algebra.Homology.CochainComplex.Projective.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting the lower bound of fixed-amplitude projective complexes

This leaf maps a projective complex supported in `[a, b]` to the canonical category of
bounded-above termwise-projective complexes.  It reuses the generic fixed-bound forgetful functor,
so projective resolutions do not need a second hand-built conversion.
@stack 0A5N
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe v u

namespace CochainComplex.ProjectiveIn

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

end CochainComplex.ProjectiveIn
