/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek
import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.InvertibleKernel

/-!
# Presentation independence for upper shriek

This module re-exports finite polynomial presentations of ring maps. Such a
presentation factors a ring map through a polynomial ring in finitely many variables
by a surjection that agrees with the ring map on coefficients. The module also
imports derived coextension for invertible kernels as a private dependency.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

variable {R A : Type u} [CommRing R] [CommRing A]
  [IsNoetherianRing R] [IsNoetherianRing A]

end CategoryTheory.ModuleCat.UpperShriek.Presentation
