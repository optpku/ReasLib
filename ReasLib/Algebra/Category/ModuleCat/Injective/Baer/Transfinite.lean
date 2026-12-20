/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Injective.Baer.Functorial
public import ReasLib.Algebra.Category.ModuleCat.OrdinalSmall
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Definition
public import ReasLib.CategoryTheory.SmallObject.BoundedIteration

@[expose] public section

/-!
# Transfinite Baer Enlargements

The natural one-step Baer inclusion determines a successor structure on endofunctors of
`ModuleCat R`.  Its ordinal-bounded iteration is the specific functor `M ↦ M_α` used in Baer's
argument.  The cardinal bound on ideals supplies ordinal smallness, hence the ideal-extension
criterion and injectivity at a sufficiently large limit stage.
-/

open CategoryTheory
open CategoryTheory.SmallObject
open CategoryTheory.SmallObject.SuccStruct

universe v u

namespace ModuleCat.Baer

variable (R : Type u) [Ring R]

/-- A canonical regular ordinal whose cofinality dominates the ideal lattice of `R`. -/
@[stacks 05NX "canonical Baer ordinal"]
noncomputable def injectiveOrdinal : Ordinal.{max u v} :=
  Cardinal.ord <|
    Order.succ (Cardinal.aleph0 ⊔ Cardinal.lift.{v} (Cardinal.mk (Ideal R)))

end ModuleCat.Baer
