/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Pretriangulated
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated functors induced by differential graded functors

A differential graded functor compatible with shifts induces a triangulated functor on homotopy
categories.  This leaf keeps the triangulated dependency above the basic DG-functor construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v w

namespace DifferentialGradedCategory.DgFunctor

variable {R : Type u} [CommRing R]
variable {A : Type v} {B : Type w}
variable [DifferentialGradedCategory R A] [DifferentialGradedCategory R B]

namespace IsTriangulatedFor

end IsTriangulatedFor

end DifferentialGradedCategory.DgFunctor
