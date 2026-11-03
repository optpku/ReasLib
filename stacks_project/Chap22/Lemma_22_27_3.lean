/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Functoriality
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedCategory

universe u v w

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

variable {x₁ y₁ x₂ y₂ : Comp R A}  

/- Lemma 22.27.3 (09P7): a homotopy-commutative square extends to a morphism between the
associated admissible-cone triangles in the DG homotopy category. -/

/- The construction-level API retains the explicit closed map between the two cone objects. -/

