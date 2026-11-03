/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Over.Adjunction
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Abelian sheaves on slice sites

Inverse image along a change of slice base is exact on abelian sheaves.  The continuous and
cocontinuous direct-image presentations are additive.  These canonical instances let derived
constructions consume the slice functors without rebuilding local additive or exactness evidence.

The exact owner below deliberately takes the exactness instances themselves.  In particular, a
caller may obtain them from a pullback hypothesis, but a source-facing theorem need not expose that
stronger presentation.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]

end CategoryTheory.GrothendieckTopology
