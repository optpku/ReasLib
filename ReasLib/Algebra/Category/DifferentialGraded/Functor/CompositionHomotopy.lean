/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Composition
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of the Functors Induced by Differential Graded Functors

This leaf records how strict identity and composition of differential graded
functors act on closed degree-zero morphisms and on their homotopy categories.
It keeps those functoriality formulas separate from the construction of the
individual induced functors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {A : Type v} {B : Type w} {C : Type z}
variable [DA : DifferentialGradedCategory R A]
variable [DB : DifferentialGradedCategory R B]
variable [DC : DifferentialGradedCategory R C]

namespace DgFunctor

end DgFunctor

end DifferentialGradedCategory
