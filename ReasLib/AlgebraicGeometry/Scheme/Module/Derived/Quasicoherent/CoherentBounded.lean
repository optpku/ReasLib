/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Proper

/-!
# Boundedness interfaces for coherent complexes and proper pushforward

This module re-exports the proper pushforward interface for exceptional
inverse image. Its exports include the inclusion from bounded-below coherent
complexes into complexes with quasi-coherent cohomology, bounded-below models
of the right adjoint to derived pushforward, and sheaf-valued traces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
