/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Localization.BaseChange
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.BaseChange
public import ReasLib.RingTheory.Smooth.NeronBlowup.Core

/-!
# Localization of affine Neron blowups

This file records the localized factorization and the base-change comparison
away from the closed center.
-/

@[expose] public section

noncomputable section

open Ideal IsLocalRing
open scoped AffineBlowupChart TensorProduct

universe u v

namespace Algebra.DVR.Factorization

variable {R : Type u} {L : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
variable [Algebra R L]

end Algebra.DVR.Factorization
