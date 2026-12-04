/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.HilbertFinitePresentation

/-!
# Finite presentation of Hilbert loci

This module re-exports the Hilbert Quot development on separatedness and finite
presentation over the base. The imported module concerns the locus of quotients
with a fixed Hilbert polynomial, for a finitely presented module and a relatively
ample invertible sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hilbert

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)
  [FinitePresentation f] [Separated f]  
   (P : ℤ → ℤ)

end AlgebraicGeometry.AlgebraicSpace.Hilbert
