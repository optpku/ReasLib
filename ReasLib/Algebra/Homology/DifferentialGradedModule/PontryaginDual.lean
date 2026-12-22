/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Transport
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Linear
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful

/-!
# Pontryagin duals of differential graded modules

This file constructs the character dual of a left differential graded module as a right
differential graded module.  The construction is contravariantly functorial and supplies the
distinguished right module `Aᵛ` used by property I.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace LeftDifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/-- The target degree of the differential on the character dual. -/
@[stacks 0FQD "degree transport for the Pontryagin-dual differential",
  stacks 0FQD "degree transport for the right Pontryagin-dual differential"]
theorem pontryaginDual_d_index (n : ℤ) : -(n + 1) + 1 = -n :=
  (congrArg (fun z : ℤ ↦ z + 1) (neg_add n 1)).trans (neg_add_cancel_right (-n) 1)

/-- The target degree of the left action used to define the right action on the character
dual. -/
@[stacks 0FQD "degree transport for the Pontryagin-dual action"]
theorem pontryaginDual_smul_index (p i : ℤ) : i + -(p + i) = -p :=
  (congrArg (fun z : ℤ ↦ i + z) (neg_add_rev p i)).trans
    (add_neg_cancel_left i (-p))

end LeftDifferentialGradedModule

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

end CochainDGAlgebra

/-- Reusable notation for the distinguished Pontryagin-dual right DG module. -/
scoped[DifferentialGradedModule] postfix:max "ᵛ" => CochainDGAlgebra.dualRegularModule
