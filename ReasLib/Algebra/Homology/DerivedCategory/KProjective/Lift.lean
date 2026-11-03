/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.MappingCone.Homology
public import ReasLib.Algebra.Homology.DerivedCategory.KProjective.Bounded
public import ReasLib.Algebra.Homology.DerivedCategory.KProjective.Vanishing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopy lifting from supported K-projective complexes

The generic theorem is stated for a K-projective source.  The `ProjectiveMinus` companion is the
bounded-above termwise-projective specialization used by the textbook application.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace IsKProjective

end IsKProjective

namespace ProjectiveMinus

end ProjectiveMinus

end CochainComplex
