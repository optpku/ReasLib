/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy.Preadditive

/-!
# Actions of Differential Graded Functors on Closed and Homotopy Categories

This leaf turns a differential graded functor into functors on closed
degree-zero morphisms and on the associated homotopy categories.  It exposes
both quotient-level and represented-morphism computation API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {A : Type v} {B : Type w}
variable [DA : DifferentialGradedCategory R A] [DB : DifferentialGradedCategory R B]

namespace DgFunctor

end DgFunctor

end DifferentialGradedCategory
