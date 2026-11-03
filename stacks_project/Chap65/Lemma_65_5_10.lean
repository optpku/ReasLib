/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.RepresentablePresheaf.RelativelyRepresentable
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u v

/- Lemma 65.5.10: for a presheaf of sets on `(Sch/S)_fppf`, representability of its diagonal,
representability of every Yoneda section, and representability of every pairwise section pullback
are equivalent. -/

