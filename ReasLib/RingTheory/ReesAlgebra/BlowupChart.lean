/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.ReesAlgebra.Grading.Structure

/-!
# Affine charts of Rees-algebra blowups

For an ideal `I` and an element `a : I`, this file defines the affine chart
obtained by homogeneous localization of `reesAlgebra I` at `a t`.  It keeps the
construction entirely ring-theoretic and supplies the comparison map to the
ordinary localization away from `a`.
-/

@[expose] public section

noncomputable section

universe u v

open HomogeneousLocalization
open scoped DirectSum

section

variable {R : Type u} [CommRing R]
variable (I : Ideal R)

/-- For `a ∈ I`, the affine blowup chart
`R[I / a]` is the degree-zero homogeneous localization of `reesAlgebra I` at
the degree-one element `a t`. -/
@[stacks 052Q]
abbrev affineBlowupChart (a : I) :=
  Away (ReesAlgebra.Grading.grade I) (ReesAlgebra.Grading.degreeOne I a)

namespace AffineBlowupChart

/-! The scoped notation `R[I / a]` names `affineBlowupChart I a`. -/
scoped syntax:max term:max "[" term:max " / " term:max "]" : term

/-! Elaborate `R[I / a]` as the affine blowup chart associated to `a : I`. -/
scoped macro_rules (kind := AffineBlowupChart.«term_[_/_]»)
  | `($R[$I / $a]) => `(@affineBlowupChart $R _ $I $a)

/-- A center element together with the nonzero condition required for ordinary fraction maps. -/
@[stacks 052Q "affine blowup chart nonzero parameter"]
abbrev NonzeroParameter (J : Ideal R) := { a : J // (a : R) ≠ 0 }

end AffineBlowupChart

open scoped AffineBlowupChart

/-- The canonical map from `R` into the homogeneous-localization affine chart
`R[I / a]`. -/
@[stacks 052Q "affine blowup chart algebra map"]
protected noncomputable abbrev AffineBlowupChart.algebraMap (a : I) : R →+* R[I / a] :=
  (fromZeroRingHom (ReesAlgebra.Grading.grade I)
    (Submonoid.powers (ReesAlgebra.Grading.degreeOne I a))).comp
    (ReesAlgebra.Grading.zeroAlgebraMap I)

namespace AffineBlowupChart

end AffineBlowupChart

/-- Evaluation of the Rees algebra at `t = 1` after localizing away from
`a`. -/
@[stacks 07Z3 "Rees algebra evaluation in localization"]
noncomputable def AffineBlowupChart.reesMap (a : I) :
    reesAlgebra I →+* Localization.Away a.1 :=
  (Polynomial.eval₂RingHom (algebraMap R (Localization.Away a.1)) 1).comp
    (reesAlgebra I).toSubring.subtype

namespace AffineBlowupChart

end AffineBlowupChart

end
