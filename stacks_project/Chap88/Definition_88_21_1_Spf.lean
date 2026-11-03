/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.CompleteDVR

/-!
# Complete discrete valuation ring formal spectra

The formal spectrum consists of morphisms that fppf-locally factor through a
maximal-ideal power stage. Extensions of complete discrete valuation rings
induce the canonical contravariant morphisms of these formal spectra.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace
open AlgebraicGeometry.AffineFormalAlgebraicSpace IsLocalRing

universe u

