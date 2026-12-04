/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ArtinApproximation.TwoStage
public import ReasLib.RingTheory.AdicCompletion.Noetherian
import ReasLib.AlgebraicGeometry.Scheme.ArtinApproximation.ConormalAlgebra
import ReasLib.RingTheory.AdicCompletion.LocalMap.Flat
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.InfinitesimalLifting
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Smooth

/-!
# Two-stage étale Artin approximation

This module re-exports the two-stage Artin approximation imports, which bring together
étale approximation, completion of local rings, and points of scheme pullbacks. It also
exports the Noetherianity results for adic completions and the comparison identifying the
quotient by the extended defining ideal with the original quotient.
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.ArtinApproximation

end AlgebraicGeometry.ArtinApproximation
