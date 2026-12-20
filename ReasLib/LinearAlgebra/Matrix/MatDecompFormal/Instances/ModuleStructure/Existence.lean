/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.ModuleStructure.Direct
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Gauss.Elementary
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Smith.PIDBridge

/-!
# Smith reduction of finite presentations

Over a commutative semiring, a uniform Smith step oracle supplies rectangular
descent for finite presentation matrices. Over a principal ideal domain, every
finite ordered presentation matrix admits invertible changes of relation and
generator coordinates to strengthened Smith normal form.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

variable {R : Type v} [CommSemiring R]

/-- A rectangular presentation admits Smith reduction if it lies outside the
positive rectangular subtype or its measure is at most the base measure. -/
theorem moduleStructure_base_univ (x : RectUniverse R) :
    ((∀ (x_sub : PosRectUniverse R), (x_sub : RectUniverse R) ≠ x) ∨
      rectSubtypeμ x ≤ rectSubtypeμBase) →
      ModuleStructure_P x := by
  intro hx
  change HasPIDModuleStructure x.A
  exact hasPIDModuleStructure_of_smith (smith_base_univ x hx)

/-- The rectangular descent strategy for Smith reduction of presentations,
assembled from the Smith step oracle and its compatible transport and lift laws. -/
noncomputable def moduleStructure_strategy_data
    (oracle :
      ∀ {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
        [Nonempty rel] [Fintype gen] [DecidableEq gen] [LinearOrder gen]
        [Nonempty gen],
        ModuleStructureStepOracle R rel gen)
    (hooks : ModuleStructureDescentHooks R oracle) :
    RectStrategyData R ModuleStructure_P :=
  mkRectStrategyData
    (moduleStructure_strategy_core R oracle)
    (moduleStructure_strategy_proof R oracle hooks)

/-- Rectangular induction for Smith reduction of presentations, using the
empty-axis base case and the strategy determined by the oracle and its laws. -/
noncomputable def moduleStructure_framework_inst
    (oracle :
      ∀ {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
        [Nonempty rel] [Fintype gen] [DecidableEq gen] [LinearOrder gen]
        [Nonempty gen],
        ModuleStructureStepOracle R rel gen)
    (hooks : ModuleStructureDescentHooks R oracle) :
    RectSubtypeInductionInstance R :=
  mkRectSubtypeInductionInstanceFromStrategy
    ModuleStructure_P
    moduleStructure_base_univ
    (moduleStructure_strategy_data oracle hooks)

/-- Over a commutative semiring, a Smith step oracle on nonempty finite ordered
axes and compatible transport and lift laws give Smith reduction for every
finite ordered presentation matrix. -/
theorem exists_structure_of_presentation_framework
    (oracle :
      ∀ {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
        [Nonempty rel] [Fintype gen] [DecidableEq gen] [LinearOrder gen]
        [Nonempty gen],
        ModuleStructureStepOracle R rel gen)
    (hooks : ModuleStructureDescentHooks R oracle)
    {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
    [Fintype gen] [DecidableEq gen] [LinearOrder gen]
    (A : Matrix rel gen R) :
    HasPIDModuleStructure A := by
  have hP :
      (moduleStructure_framework_inst oracle hooks).P (RectUniverse.ofMatrix A) :=
    RectSubtypeInductionInstance.prove_for_matrix
      (inst := moduleStructure_framework_inst oracle hooks) A
  exact hP

/-- A uniform Smith step oracle on nonempty finite ordered axes over a
commutative semiring gives Smith reduction for every finite ordered
presentation matrix by rectangular descent. -/
theorem exists_structure_of_presentation_oracle
    (oracle :
      ∀ {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
        [Nonempty rel] [Fintype gen] [DecidableEq gen] [LinearOrder gen]
        [Nonempty gen],
        ModuleStructureStepOracle R rel gen)
    {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
    [Fintype gen] [DecidableEq gen] [LinearOrder gen]
    (A : Matrix rel gen R) :
    HasPIDModuleStructure A :=
  exists_structure_of_presentation_framework oracle
    (moduleStructure_descent_hooks R oracle) A

section PublicPID

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/--
For a finite ordered presentation matrix `A` over a principal ideal domain,
there are invertible matrices `P` and `Q` with `P * A * Q` in strengthened
Smith normal form, with the nonzero pivots ordered by divisibility.
-/
theorem exists_presented_pid_module_structure
    {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
    [Fintype gen] [DecidableEq gen] [LinearOrder gen]
    (A : Matrix rel gen R) :
    HasPresentedPIDModuleStructure A := by
  simpa [HasPresentedPIDModuleStructure] using
    (hasPIDModuleStructure_of_smith
      (exists_smith_normal_form (R := R) A))

/-- A finite ordered presentation matrix over a principal ideal domain admits
invertible row and column changes to strengthened Smith normal form. -/
theorem exists_structure_of_presentation_pid
    {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
    [Fintype gen] [DecidableEq gen] [LinearOrder gen]
    (A : Matrix rel gen R) :
    HasPIDModuleStructure A :=
  exists_presented_pid_module_structure A

/-- A finite ordered presentation over a principal ideal domain has a Smith
normal-form presentation with ordered pivot divisibility. -/
theorem exists_structure_of_presentation
    {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
    [Fintype gen] [DecidableEq gen] [LinearOrder gen]
    (A : Matrix rel gen R) :
    HasPIDModuleStructure A :=
  exists_structure_of_presentation_pid A

end PublicPID

/--
For a finitely generated module `M` over a principal ideal domain, a supplied
decomposition bridge gives a free rank and ordered cyclic quotients with a
linear equivalence `M ≃ₗ[R] R^freeRank × ∏ᵢ R/(dᵢ)`. A zero factor `dᵢ`
contributes a free coordinate.
-/
theorem exists_pid_module_structure_of_bridge
    {R M : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (bridge : PIDModuleDecompositionBridge R M) :
    ∃ freeRank torsionData,
      PIDModuleDecomposition R M freeRank torsionData :=
  bridge.exists_decomposition

section Field

variable {R : Type v} [Field R]

/--
A finite ordered presentation matrix over a field admits Smith reduction by
rectangular descent, with Smith steps supplied by Gauss rank reduction.
-/
theorem exists_structure_of_presentation_field
    {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
    [Fintype gen] [DecidableEq gen] [LinearOrder gen]
    (A : Matrix rel gen R) :
    HasPIDModuleStructure A :=
  exists_structure_of_presentation_oracle
    (R := R)
    (fun {p q} [Fintype p] [DecidableEq p] [LinearOrder p] [Nonempty p]
      [Fintype q] [DecidableEq q] [LinearOrder q] [Nonempty q] =>
        smithStepOracleOfGauss R p q (gaussRankStepOracle R p q))
    A

/--
A finite ordered presentation matrix over a field has an equivalent
strengthened Smith normal-form presentation, using the Smith step oracle
induced by Gauss rank reduction.
-/
theorem exists_presented_module_structure_field
    {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
    [Fintype gen] [DecidableEq gen] [LinearOrder gen]
    (A : Matrix rel gen R) :
    HasPresentedPIDModuleStructure A :=
  exists_structure_of_presentation_field A

end Field

end MatDecompFormal.Instances
