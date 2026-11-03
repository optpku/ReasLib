/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Triangulated
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCones

universe u v w

variable {R : Type u} [CommRing R]
variable {A : Type v} {B : Type w}
variable [DifferentialGradedCategory R A] [DifferentialGradedCategory R B]

variable (F : DgFunctor R A B) 

/- Lemma 22.27.17 (0FQF): a shift-compatible DG functor between categories whose triangulations
are presented by admissible-cone systems is exact when it maps source cones to target cones. -/

-- Construction-facing bridge: the canonical cone-generated pretriangulations need no separate
-- `Presents` witnesses.

