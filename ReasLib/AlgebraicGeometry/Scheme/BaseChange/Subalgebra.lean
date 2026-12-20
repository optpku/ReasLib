/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Affine

/-!
# Affine base change along a subalgebra

This leaf records the canonical map from base change along `A → B` to base
change along a subalgebra `A' ⊆ B`.  The construction is independent of any
finite-generation or descent theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.AffineBaseChange.Subalgebra

/-- The canonical morphism from the affine base change along `A → B` to the one along
the subalgebra `A' ⊆ B`. -/
noncomputable abbrev map
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (A' : Subalgebra A B) :
    Scheme.AffineBaseChange.baseChange A B f ⟶ Scheme.AffineBaseChange.baseChange A A' f :=
  Scheme.AffineBaseChange.mapAlg f A'.val

end Scheme.AffineBaseChange.Subalgebra

end AlgebraicGeometry
