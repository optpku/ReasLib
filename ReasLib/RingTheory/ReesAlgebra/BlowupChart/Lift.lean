/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.RingTheory.Ideal.Principal
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.ChartMap

/-!
# Maps from affine blowup charts to discrete valuation rings

An affine blowup chart `R[I / a]` maps canonically to a discrete valuation ring `B`
whenever a ring map `f : R →+* B` sends `a` to a nonzero element dividing the
image of every element of `I`.  On a homogeneous fraction of degree `n`, the
map takes the canonical DVR quotient of its evaluated numerator by its evaluated
denominator.
-/

@[expose] public section

noncomputable section

open HomogeneousLocalization
open scoped AffineBlowupChart

universe u v

namespace AffineBlowupChart

variable {R : Type u} [CommRing R]
variable {B : Type v} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]

/-- Compatible center data whose distinguished parameter has nonzero image in a target discrete
valuation ring. -/
@[stacks 052Q "affine blowup chart DVR map"]
structure ChartMap.DVR (I : Ideal R) (a : I) extends ChartMap (B := B) I a where
  /-- The image of the distinguished chart parameter is nonzero. -/
  parameter_ne_zero : toChartMap.toRingHom a.1 ≠ 0

/-- Evaluation at `t = 1` of the Rees algebra, followed by a ring map `R →+* B`. -/
def reesEval (I : Ideal R) (f : R →+* B) : reesAlgebra I →+* B :=
  (Polynomial.eval₂RingHom f 1).comp (reesAlgebra I).toSubring.subtype

namespace ChartMap

namespace DVR

/-- Build DVR chart data from the ideal-theoretic form of its center containment condition. -/
@[stacks 052Q "DVR chart map from center containment"]
def ofMapCenterLe {I : Ideal R} {a : I} (f : R →+* B)
    (parameter_ne_zero : f a.1 ≠ 0)
    (map_center_le : Ideal.map f I ≤ Ideal.span {f a.1}) : DVR (B := B) I a where
  toChartMap := ChartMap.ofMapCenterLe f map_center_le
  parameter_ne_zero := parameter_ne_zero

/-- The value in the target DVR of a same-degree homogeneous fraction before passing to the
quotient. -/
def quotientValue {I : Ideal R} {a : I} (g : DVR (B := B) I a)
    (x : HomogeneousLocalization.NumDenSameDeg (ReesAlgebra.Grading.grade I)
      (Submonoid.powers (ReesAlgebra.Grading.degreeOne I a))) : B :=
  IsDiscreteValuationRing.quotient
    (reesEval I g.toChartMap.toRingHom x.num) (reesEval I g.toChartMap.toRingHom x.den)

end DVR

end ChartMap

end AffineBlowupChart
