/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Triangle
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated DifferentialGradedCategory

universe u v w

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

/- Lemma 22.27.1 (09P6): a graded-split short complex in a differential graded category with
compatible shifts determines its canonical triangle in the DG homotopy category. -/

/- All three consecutive composites in the canonical triangle vanish. -/

/- The owner retains both standard formulas `π d s` and `-d(π) s` for the boundary. -/

