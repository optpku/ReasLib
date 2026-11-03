/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Residue
public import ReasLib.RingTheory.Localization.FractionRing.Separable
public import ReasLib.RingTheory.RingHom.IndSmooth.Factorization
import ReasLib.RingTheory.Smooth.NeronBlowup.Termination

/-!
# Ind-smooth weakly unramified extensions of DVRs

Neron desingularization supplies smooth factorizations of all finitely
presented test algebras.  The generic factorization criterion then identifies
the extension map as a filtered colimit of smooth maps.
-/

@[expose] public section

universe u v

open IsLocalRing

namespace IsExtensionOfDiscreteValuationRings.WeaklyUnramified

variable {R : Type u} {L : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
variable [Algebra R L] [IsExtensionOfDiscreteValuationRings R L]
variable [IsExtensionOfDiscreteValuationRings.WeaklyUnramified R L]

end IsExtensionOfDiscreteValuationRings.WeaklyUnramified
