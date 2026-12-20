/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.LinearAlgebra.TensorProduct.Domination
public import ReasLib.RingTheory.Flatness.MittagLeffler.KernelFactorization.ULift
public import ReasLib.RingTheory.Flatness.MittagLeffler.TailFactorization
import ReasLib.LinearAlgebra.TensorProduct.Domination.FinitePresentation
import ReasLib.Algebra.Category.ModuleCat.PushoutQuotient
import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact.Criteria
import Mathlib.CategoryTheory.Presentable.Directed

@[expose] public section

/-!
# Mittag-Leffler Directed Presentations

This file separates the intrinsic tensor-kernel condition on a module from the four conditions
on a directed presentation and records their reusable pairwise comparison API.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w x

noncomputable section

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]

namespace Presentation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
variable {M : Type (max u v)} [AddCommGroup M] [Module R M]

/-- The transition maps of a directed presentation eventually tensor-kernel dominate its
structure maps to the presented module. -/
@[stacks 059E "stage domination"]
abbrev StageDomination
    (P : ColimitPresentation I (ModuleCat.of.{max u v} R M)) : Prop :=
  ∀ i : I, ∃ (j : I) (hij : i ≤ j),
    LinearMap.Dominates.{u, max u v, max u v, max u v}
      (P.diag.map (homOfLE hij)).hom (P.ι.app i).hom

set_option maxHeartbeats 600000 in
private theorem exists_later_stage_rTensor_eq_zero
    (P : ColimitPresentation I (ModuleCat.of.{max u v} R M))
    {i : I} (Q : Type (max u v)) [AddCommMonoid Q] [Module R Q]
    (z : P.diag.obj i ⊗[R] Q)
    (hz : ((P.ι.app i).hom.rTensor Q) z = 0) :
    ∃ (j : I) (hij : i ≤ j),
      (((P.diag.map (homOfLE hij)).hom.rTensor Q) z = 0) := by
  let addQ : AddCommMonoid Q := inferInstance
  letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup R
  letI : AddCommMonoid Q := addQ
  obtain ⟨j, e, he⟩ :=
    LinearMap.exists_later_stage_rTensor_eq_zero.{u, v}
      (R := R) (J := I) (L := Q) (Q := M) (P := P) (j := i) (a := z) hz
  let hij : i ≤ j := leOfHom e
  exact ⟨j, hij, by simpa only [Subsingleton.elim e (homOfLE hij)] using he⟩

end Presentation

section Intrinsic

variable {N : Type w} [AddCommGroup N] [Module R N]

end Intrinsic

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
variable {M : Type (max u v)} [AddCommGroup M] [Module R M]

end Module.MittagLeffler
