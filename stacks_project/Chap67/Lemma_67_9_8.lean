/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Descent
import StacksCheckRecall

/-!
# Descent of separation along a universally closed surjection

A surjective universally closed morphism of algebraic spaces sends a
quasi-separated (resp. separated) source to a quasi-separated (resp.
separated) target, both absolutely and relatively over a base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

open AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.9.8: a surjective universally closed morphism descends absolute
quasi-separatedness and separatedness, and both properties relative to any
algebraic-space base. -/

