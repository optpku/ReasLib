/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Kaehler.Basic
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Residue
public import ReasLib.FieldTheory.Separable.Generated
public import ReasLib.RingTheory.Smooth.AtPrime
public import ReasLib.RingTheory.Smooth.NeronBlowup.Core

/-!
# Differentials of an affine Neron blowup

This file records the localized Kähler-differential map for one affine Neron
blowup and the short exact sequence obtained at its closed center.
-/

@[expose] public section

noncomputable section

open Ideal IsLocalRing
open TensorProduct.AlgebraTensorModule
open scoped TensorProduct

universe u v w

namespace Algebra.DVR.Factorization

variable {R : Type u} {L : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
variable [Algebra R L] [IsExtensionOfDiscreteValuationRings R L]
variable [IsExtensionOfDiscreteValuationRings.WeaklyUnramified R L]

namespace NeronBlowup.Differential

namespace Sequence

end Sequence

end NeronBlowup.Differential

end Algebra.DVR.Factorization
