/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.Algebra.Algebra.Tower
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Algebra
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Algebra charts for homogeneous localization

This leaf owns only the algebra-side chart data.  The neutral homogeneous-localization `Algebra`
leaf supplies the canonical base-algebra and scalar-tower instances; module comparisons and
finiteness conditions belong to the module-enriched `Model` leaf.
-/

noncomputable section

universe u u' ui us

namespace HomogeneousLocalization

namespace AlgebraChart

variable {R : Type u} {R' : Type u'}
variable [CommRing R] [CommSemiring R'] [Algebra R R']
variable {ι : Type ui} [AddCommMonoid ι] [DecidableEq ι] {d : ι}

/- The chart is an explicit data bundle.  Its stored structures are installed only inside the
  operations below; registering them globally would make a noncanonical chart an ambient owner. -/

end AlgebraChart

end HomogeneousLocalization
