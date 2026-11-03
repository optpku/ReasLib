/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Length
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Residue
public import ReasLib.FieldTheory.Separable.Generated
public import ReasLib.RingTheory.Smooth.NeronBlowup.Iterate
public import ReasLib.RingTheory.Smooth.NeronBlowup.SmoothnessCriterion

/-!
# Termination of affine Neron blowups

The defect used in Neron's argument is the length of the torsion submodule of
the base-changed conormal cokernel.  It is attached to a genuine smooth
surjective presentation, rather than to an abstract transition system.
-/

@[expose] public section

noncomputable section

open Ideal IsLocalRing

universe u v w x

namespace Algebra.DVR.Factorization

variable {R : Type u} {L : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
variable [Algebra R L]

namespace CenteredSmoothPresentation

variable {S : Algebra.DVR.Factorization R L} 

variable [IsExtensionOfDiscreteValuationRings R L]
variable [IsExtensionOfDiscreteValuationRings.WeaklyUnramified R L]

end CenteredSmoothPresentation

variable [IsExtensionOfDiscreteValuationRings R L]
variable [IsExtensionOfDiscreteValuationRings.WeaklyUnramified R L]

end Algebra.DVR.Factorization
