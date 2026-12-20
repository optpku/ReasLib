/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.BaseChange
public import ReasLib.RingTheory.Smooth.NeronBlowup.Core

/-!
# Affine Neron blowups from source presentations

This file owns induced closed centers on source algebras and the comparison
between a base-changed source chart and the affine Neron blowup.
-/

@[expose] public section

noncomputable section

open Ideal IsLocalRing
open scoped AffineBlowupChart TensorProduct

universe u v x

namespace Algebra.DVR.Factorization

variable {R : Type u} {L : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
variable [Algebra R L]

/-- The closed center induced by a ring map into the intermediate algebra. -/
@[stacks 0BJ3 "source closed center"]
def sourceCenter
    (S : Algebra.DVR.Factorization R L) {B : Type x} [CommRing B]
    (g : B →+* S.mid) : Ideal B :=
  Ideal.comap g S.closedIdeal

namespace sourceCenter

end sourceCenter

namespace NeronBlowup.Source

variable (S : Algebra.DVR.Factorization R L) {B : Type x} [CommRing B]
variable [Algebra R B] [Algebra B S.mid] [IsScalarTower R B S.mid]

/-- The canonical map from a source algebra into the intermediate algebra of
a DVR factorization. -/
abbrev map : B →ₐ[R] S.mid :=
  IsScalarTower.toAlgHom R B S.mid

/-- The closed center induced on a source algebra. -/
abbrev center : Ideal B :=
  S.sourceCenter (map (B := B) S).toRingHom

variable [IsExtensionOfDiscreteValuationRings R L]

namespace comparison

end comparison

namespace quotientComparison

end quotientComparison

end NeronBlowup.Source

end Algebra.DVR.Factorization
