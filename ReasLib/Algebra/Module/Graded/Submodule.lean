/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.GradedMulAction

/-!
# Internally graded homogeneous submodules

This leaf records the additive and linear-algebraic fact that a homogeneous
submodule of an internally graded module inherits the ambient grading.  The
construction is stated over one base semiring; submodules originally defined
over a larger scalar ring use this API after `Submodule.restrictScalars`.
-/

@[expose] public section

open scoped DirectSum

noncomputable section

universe u v w uA uS

namespace DirectSum.Decomposition

variable {ι : Type u} [DecidableEq ι]
variable {R : Type v} [Semiring R]
variable {M : Type w} [AddCommMonoid M] [Module R M]

/-- The degree-`i` piece of a homogeneous submodule, represented as the comap of
the ambient degree piece along the subtype inclusion. -/
@[reducible, stacks 052N "homogeneous submodule grading family"]
def submoduleGrading
    (𝒜 : ι → Submodule R M) (P : Submodule R M) :
    ι → Submodule R P :=
  fun i ↦ (𝒜 i).comap P.subtype

namespace submoduleGrading

/-- Package the ambient homogeneous components of an element of a homogeneous
submodule as an element of its inherited direct sum. -/
@[stacks 052N "homogeneous submodule grading witness"]
noncomputable def witness
    (𝒜 : ι → Submodule R M) [DirectSum.Decomposition 𝒜]
    (P : Submodule R M) (hP : SetLike.IsHomogeneous 𝒜 P) (x : P) :
    DirectSum ι (fun i ↦ ↥(submoduleGrading 𝒜 P i)) := by
  classical
  refine DFinsupp.mk (DirectSum.decompose 𝒜 (x : M)).support fun i ↦ ?_
  exact
    ⟨⟨((DirectSum.decompose 𝒜 (x : M) i.1 : 𝒜 i.1) : M), hP i.1 x.2⟩,
      (DirectSum.decompose 𝒜 (x : M) i.1).2⟩

variable {ιA : Type uA} [VAdd ιA ι]
variable {S : Type uS} [Semiring S] [Module R S]
variable [Module S M] [IsScalarTower R S M]

end submoduleGrading

end DirectSum.Decomposition
