/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.FiniteType
public import ReasLib.Algebra.Module.Equiv.Semilinear
public import ReasLib.Algebra.Module.Graded.Left
public import ReasLib.Algebra.Module.Graded.Finite
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy
public import ReasLib.RingTheory.GradedAlgebra.DegreeZero
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Away.Module
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Away.Scalar
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Finite
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Chart
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Graded homogeneous-localization models

This leaf packages the data carried by the final finite-module construction in a reusable form.
The carriers, actions, gradings, and comparison equivalences are fields of `Model`; the finiteness
conditions and the optional generation condition are named propositions.  The module chart is
delegated to `GradedModule.Left`, so downstream code sees the same carrier and instance API as any
other graded module.  Keeping the conditions separate lets a consumer use the finite module
consequences without carrying a generation hypothesis, while `Model.Spec` remains the bundled
source-facing specification.
-/

noncomputable section

universe u u' v un ui us

namespace HomogeneousLocalization

namespace Model

variable {R : Type u} {R' : Type u'} {M : Type v}
variable [CommRing R] [CommSemiring R'] [Algebra R R']
variable [AddCommMonoid M] [Module R' M]
variable {ι : Type ui} [AddCommMonoid ι] [DecidableEq ι] {d : ι}

end Model

namespace Model

variable {R : Type u} {R' : Type u'} {M : Type v}
variable [CommRing R] [CommSemiring R'] [Algebra R R']
variable [AddCommMonoid M] [Module R' M]
variable {ι : Type ui} [AddCommMonoid ι] [DecidableEq ι] {d : ι}

/- The neutral finiteness predicate is named at the model boundary so consumers do not have to
  repeat the chosen chart and graded-module instance pins.  Its mathematical payload remains the
  reusable `GradedModule.FiniteSpec` structure. -/

/- The degree-zero module below is the first genuinely model-specific carrier: it combines the
  chart's denominator with the chosen graded module.  All ambient chart projections remain available
  through `model.toAlgebraChart`, so no duplicate aliases are needed. -/

/- The target action is pulled back along the selected ring equivalence, rather than inferred from
  an arbitrary ambient `Algebra R'` instance. -/

end Model

end HomogeneousLocalization
