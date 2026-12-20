/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Gauss.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Gauss.Elementary

/-!
# Gauss Rank Normal Form: Framework Entry

This file assembles Gauss/rank normal form through the rectangular descent
driver.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

variable {R : Type v} [Semiring R]

/-- A rectangular matrix over a semiring admits Gauss rank normal form if it lies
outside the image of the positive rectangular subtype or if the smaller of its
row and column cardinalities is at most zero. -/
theorem gauss_base_univ (x : RectUniverse R) :
    ((∀ (x_sub : PosRectUniverse R), (x_sub : RectUniverse R) ≠ x) ∨
      rectSubtypeμ x ≤ rectSubtypeμBase) →
      GaussRank_P x := by
  intro hx
  have hzero : x.A = 0 := by
    apply Matrix.ext
    intro i j
    rcases rectSubtypeBaseDimEqZero x hx with hrow | hcol
    · have emptyRows : IsEmpty x.ι := Fintype.card_eq_zero_iff.mp hrow
      exact (emptyRows.false i).elim
    · have emptyCols : IsEmpty x.κ := Fintype.card_eq_zero_iff.mp hcol
      exact (emptyCols.false j).elim
  change HasGaussRankNormalForm x.A
  rw [hzero]
  exact hasGaussRankNormalForm_zero

/-- Pair the rectangular Gauss strategy determined by `oracle` with the supplied
backward transport and lower-right slice lift laws in `hooks`. -/
noncomputable def gauss_strategy_data
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n)
    (hooks : GaussRankDescentHooks oracle) :
    RectStrategyData R GaussRank_P :=
  mkRectStrategyData
    (gauss_strategy_core oracle)
    (gauss_strategy_proof oracle hooks)

/-- Build the rectangular induction driver for Gauss rank normal form from the
empty-axis base case and the strategy determined by `oracle` and `hooks`. -/
noncomputable def gauss_framework_inst
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n)
    (hooks : GaussRankDescentHooks oracle) :
    RectSubtypeInductionInstance R :=
  mkRectSubtypeInductionInstanceFromStrategy
    GaussRank_P
    gauss_base_univ
    (gauss_strategy_data oracle hooks)

/-- A rectangular matrix over a semiring admits Gauss rank normal form by
rectangular descent given a one-step Gauss elimination oracle for nonempty row
and column types and its matching backward transport and slice lift laws. -/
theorem exists_gauss_rank_normal_form_framework
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n)
    (hooks : GaussRankDescentHooks oracle)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasGaussRankNormalForm A := by
  have hP :
      (gauss_framework_inst oracle hooks).P (RectUniverse.ofMatrix A) :=
    RectSubtypeInductionInstance.prove_for_matrix
      (inst := gauss_framework_inst oracle hooks) A
  exact hP

/--
Framework-routed Gauss/rank-normal-form theorem using the concrete proof hooks.
The remaining input is exactly the one-step Gauss elimination oracle.
-/
theorem exists_gauss_rank_normal_form_oracle
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        GaussRankStepOracle R m n)
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasGaussRankNormalForm A :=
  exists_gauss_rank_normal_form_framework oracle (gauss_descent_hooks oracle) A

section Concrete

variable {R : Type v} [DivisionRing R]

/--
Gauss/rank-normal-form existence over a division ring, routed through the
rectangular descent driver and the concrete elementary one-step oracle.
-/
theorem exists_gauss_rank_normal_form
    {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix m n R) :
    HasGaussRankNormalForm A :=
  exists_gauss_rank_normal_form_oracle
    (R := R)
    (fun {p q} _ _ _ _ _ _ _ _ => gaussRankStepOracle R p q)
    A

end Concrete

end MatDecompFormal.Instances
