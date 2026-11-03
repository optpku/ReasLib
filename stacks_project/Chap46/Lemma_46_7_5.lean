/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Property
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.BoundedComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

/- Lemma 46.7.5: if `U = Spec A` is affine, then the canonical functor from the
bounded-below derived category of adequate module sheaves to the bounded-below derived
objects with adequate cohomology is an equivalence. -/

