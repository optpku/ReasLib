/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Hilbert.Quot
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Numerical

/-!
# Numerical loci of the Grothendieck Hilbert functor

The numerical Hilbert functor `Hilb^P_{X/B}` is `Quot^P_{𝒪_X/X/B}`, and the
morphism `Hilb^P_{X/B} ⟶ Hilb_{X/B}` is the numerical Quot inclusion transported
along `quotIso`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hilbert

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hilbert
