/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FormallySmooth
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Purity

/-!
# Formal smoothness and purity of punctured spectra

This module re-exports the scheme-level module on formal smoothness and finite étale covers
together with purity for a local ring. The local purity condition says that restriction from
the spectrum to its punctured open is essentially surjective on finite étale covers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ENat

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A B : Type u} [CommRing A] [CommRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable [IsLocalRing A] [IsLocalRing B]
variable [Algebra A B] [IsLocalHom (algebraMap A B)]

end AlgebraicGeometry.PuncturedSpectrum
