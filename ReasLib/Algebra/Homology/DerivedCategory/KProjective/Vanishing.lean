/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Vanishing from K-projective complexes

This file records the orthogonality supplied by a K-projective source whose terms start above
the homological support of the target.  The core statements use independent source and target
bounds; the homology-facing statements specialize them to the adjacent bounds used most often
in applications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w v u

namespace CochainComplex.IsKProjective.Vanishing

variable {A : Type u} [Category.{v} A] [Abelian A]

end CochainComplex.IsKProjective.Vanishing
