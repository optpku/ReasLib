/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Module.IdealPower.Submodule.Tensor
public import ReasLib.Algebra.Module.IdealPower.Submodule.Sequential
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor and ideal-power subcomplex systems

For a cochain complex `M` over a commutative ring `A`, this leaf owns the canonical
comparison

`(I ^ (n + 1))[0] ⊗ᴸ[A] M ⟶ I ^ (n + 1) M`.

The stage index is zero-based, so stage `n` uses the positive exponent `n + 1`.
The ordinary chain map is concrete: the only nonzero summand of the degree-zero
single complex is sent to the termwise ideal-power submodule by
`Ideal.PowerSubmodule.tensorMap`.

@stack 0G3N
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalCategory
open ComplexShape
open Opposite

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex

variable {A : Type u} [CommRing A]

/- The zero-based positive-exponent indexing is isolated in its own namespace so that the short
names `stage`, `step`, and `system` cannot be confused with the unshifted module stages. -/
namespace Positive

/-- The functor applying the positive adic stage `I ^ (n + 1)` termwise to cochain
complexes. -/
@[stacks 0G3N "positive ideal-power subcomplex functor"]
noncomputable abbrev complexFunctor (I : Ideal A) (n : ℕ) :
    CochainComplex (ModuleCat A) ℤ ⥤ CochainComplex (ModuleCat A) ℤ :=
  (Ideal.PowerSubmodule.functor I (n + 1)).mapHomologicalComplex (up ℤ)

/-- The positive ideal-power subcomplex `I ^ (n + 1) M`. -/
@[stacks 0G3N "positive ideal-power subcomplex"]
abbrev complex (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    CochainComplex (ModuleCat A) ℤ :=
  (complexFunctor I n).obj M

/-- The natural transition from exponent `n + 2` to exponent `n + 1` on adic
subcomplexes. -/
@[stacks 0G3N "positive ideal-power subcomplex transition"]
noncomputable abbrev complexStepNatTrans (I : Ideal A) (n : ℕ) :
    complexFunctor I (n + 1) ⟶ complexFunctor I n :=
  NatTrans.mapHomologicalComplex
    (Ideal.PowerSubmodule.inclusionNatTrans I (Nat.le_succ (n + 1))) (up ℤ)

/-- The transition `I ^ (n + 2) M ⟶ I ^ (n + 1) M`. -/
@[stacks 0G3N "positive ideal-power subcomplex stage transition"]
noncomputable abbrev complexStep
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    complex I M (n + 1) ⟶ complex I M n :=
  (complexStepNatTrans I n).app M

/-- The derived-category stage represented by `I ^ (n + 1) M`. -/
@[stacks 0G3N "positive ideal-power subcomplex derived stage"]
abbrev stage (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    DerivedCategory (ModuleCat A) :=
  DerivedCategory.Q.obj (complex I M n)

/-- The derived transition represented by the inclusion of consecutive adic
subcomplexes. -/
@[stacks 0G3N "positive ideal-power subcomplex derived transition"]
noncomputable abbrev step
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) (n : ℕ) :
    stage I M (n + 1) ⟶ stage I M n :=
  DerivedCategory.Q.map (complexStep I M n)

/-- The sequential inverse system of positive ideal-power subcomplexes. -/
@[stacks 0G3N "positive ideal-power subcomplex derived system"]
noncomputable abbrev system
    (I : Ideal A) (M : CochainComplex (ModuleCat A) ℤ) :
    SequentialInverseSystem (DerivedCategory (ModuleCat A)) :=
  Functor.ofOpSequence (X := fun n ↦ stage I M n) (step I M)

/-- The degree-zero cochain complex on the regular-module stage `I ^ (n + 1)`. -/
@[stacks 0G3N "positive ideal-power regular single complex"]
abbrev singleStage (I : Ideal A) (n : ℕ) : CochainComplex (ModuleCat A) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).obj
    (Ideal.PowerSubmodule.positiveStageObj I (ModuleCat.of A A) n)

/-- The cochain map between consecutive degree-zero regular ideal-power stages. -/
@[stacks 0G3N "positive ideal-power regular single-complex transition"]
noncomputable abbrev singleStep (I : Ideal A) (n : ℕ) :
    singleStage I (n + 1) ⟶ singleStage I n :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).map
    (Ideal.PowerSubmodule.positiveStep I (ModuleCat.of A A) n)

end Positive

end CategoryTheory.DerivedCategory.IdealPower.SubmoduleComplex
