/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Admissible
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Strictifying homotopy-commutative squares

An admissibly monic top map permits strictification on the right, and an admissibly epic bottom
map permits the dual strictification on the left.
-/

open CategoryTheory

universe u v w

namespace DifferentialGradedCategory.Comp

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

namespace IsAdmissibleMono

end IsAdmissibleMono

namespace IsAdmissibleEpi

end IsAdmissibleEpi

end DifferentialGradedCategory.Comp
