/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.FinitePresentation

/-!
# Space-level quotient points of a quasi-coherent module

This module extends the scheme-level quotient points of `Q_{F/X/B}` to an algebraic
space `T` over `S`, via a morphism `h : T ⟶ B` and a kernel-identified quotient of
the pullback of `F` to `X ×_{B,h} T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The canonical map `X_{T'} ⟶ X_T` induced by a morphism `a : T' ⟶ T` over `B`. -/
def spaceFiberMap {T T' : AlgebraicSpace S} (f : X ⟶ B) (h : T ⟶ B) (a : T' ⟶ T) :
    pullback f (a ≫ h) ⟶ pullback f h :=
  pullback.map f (a ≫ h) f h (𝟙 X) a (𝟙 B)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    (Category.comp_id (a ≫ h))

namespace SpacePoint

end SpacePoint

namespace SpaceQuotient

end SpaceQuotient

namespace FpSpacePoint

end FpSpacePoint

namespace FpSpaceQuotient

end FpSpaceQuotient

end AlgebraicGeometry.AlgebraicSpace.Quot
