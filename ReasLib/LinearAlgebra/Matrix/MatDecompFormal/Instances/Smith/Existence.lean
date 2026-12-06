/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Smith.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Gauss.Existence

/-!
# Smith normal form by rectangular descent

Rectangular descent proves Smith normal form over a commutative semiring from
a uniform one-step oracle, with a zero matrix as the base case when either axis
is empty. Over a field, elementary Gauss reduction supplies the one-step oracle.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

variable {R : Type u} [CommSemiring R]

/--
Given a Gauss rank-reduction step oracle for all nonempty finite ordered axes
over a commutative semiring, obtain Smith normal form by converting the completed
Gauss rank-normal-form witness.
-/
theorem exists_smith_normal_form_rank_oracle
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasSmithNormalForm A := by
  exact hasSmithNormalForm_of_gauss
    (exists_gauss_rank_normal_form_oracle oracle A)

/-- A rectangular matrix outside the positive subtype or at or below the base
measure has an empty axis, so it has Smith normal form as a zero matrix. -/
theorem smith_base_univ (x : RectUniverse R) :
    ((∀ (x_sub : PosRectUniverse R), (x_sub : RectUniverse R) ≠ x) ∨
      rectSubtypeμ x ≤ rectSubtypeμBase) →
      Smith_P x := by
  intro hx
  have hzero : x.A = 0 := by
    apply Matrix.ext
    intro i j
    rcases rectSubtypeBaseDimEqZero x hx with hrow | hcol
    · have emptyRows : IsEmpty x.ι := Fintype.card_eq_zero_iff.mp hrow
      exact (emptyRows.false i).elim
    · have emptyCols : IsEmpty x.κ := Fintype.card_eq_zero_iff.mp hcol
      exact (emptyCols.false j).elim
  change HasSmithNormalForm x.A
  rw [hzero]
  exact hasSmithNormalForm_zero

/-- Pair the rectangular Smith strategy determined by `oracle` with the backward
transport and lower-right slice lift laws supplied by `hooks`. -/
noncomputable def smith_strategy_data
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SmithStepOracle R m n)
    (hooks : SmithDescentHooks R oracle) :
    RectStrategyData R Smith_P :=
  mkRectStrategyData
    (smith_strategy_core R oracle)
    (smith_strategy_proof R oracle hooks)

/-- Assemble rectangular induction for the Smith normal-form predicate from its
empty-axis base case and the strategy determined by `oracle` and `hooks`. -/
noncomputable def smith_framework_inst
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SmithStepOracle R m n)
    (hooks : SmithDescentHooks R oracle) :
    RectSubtypeInductionInstance R :=
  mkRectSubtypeInductionInstanceFromStrategy
    Smith_P
    smith_base_univ
    (smith_strategy_data oracle hooks)

/-- A finite rectangular matrix over a commutative semiring has Smith normal form
by rectangular induction given a uniform Smith step oracle on nonempty axes and
its matching transport and lift laws. -/
theorem exists_smith_normal_form_framework
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SmithStepOracle R m n)
    (hooks : SmithDescentHooks R oracle)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasSmithNormalForm A := by
  have hP :
      (smith_framework_inst oracle hooks).P (RectUniverse.ofMatrix A) :=
    RectSubtypeInductionInstance.prove_for_matrix
      (inst := smith_framework_inst oracle hooks) A
  exact hP

/-- A finite rectangular matrix over a commutative semiring has Smith normal form
by rectangular descent given a uniform Smith step oracle on nonempty axes, which
also supplies the transport and lift laws. -/
theorem exists_smith_normal_form_framework_oracle
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        SmithStepOracle R m n)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasSmithNormalForm A := by
  exact exists_smith_normal_form_framework oracle (smith_descent_hooks R oracle) A

/--
Given a Gauss rank-reduction step oracle for all nonempty finite ordered axes
over a commutative semiring, obtain Smith normal form by converting each Gauss
step into a Smith step and applying Smith rectangular descent.
-/
theorem exists_smith_normal_form_framework_gauss_oracle
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasSmithNormalForm A := by
  exact exists_smith_normal_form_framework_oracle
    (fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        smithStepOracleOfGauss R p q (oracle (m := p) (n := q)))
    A

section Field

variable {R : Type u} [Field R]

/--
A finite rectangular matrix over a field has Smith normal form by rectangular
descent using elementary Gauss reduction for each Smith step.
-/
theorem exists_smith_normal_form_field
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasSmithNormalForm A := by
  exact exists_smith_normal_form_framework_gauss_oracle
    (R := R)
    (fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        gaussRankStepOracle R p q)
    A

/-- Every matrix over a field with finite linearly ordered row and column index
types has Smith normal form. -/
theorem exists_smith_normal_form_field_alias
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasSmithNormalForm A :=
  exists_smith_normal_form_field A

end Field

end MatDecompFormal.Instances
