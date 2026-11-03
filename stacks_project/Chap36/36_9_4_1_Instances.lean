/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Exact

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

variable {R : CommRingCat.{u}}

/- Compatibility checks for the canonical exactness API of affine tilde sheafification. -/

#check
  (inferInstance :
    (AlgebraicGeometry.tilde.functor R).PreservesZeroMorphisms)

#check
  (inferInstance : (AlgebraicGeometry.tilde.functor R).Additive)

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

/-- Affine tilde sheafification over a commutative ring is additive. -/
noncomputable instance tildeAdditive {A : Type u} [CommRing A] :
    (AlgebraicGeometry.tilde.functor (CommRingCat.of A)).Additive :=
  let hTildeLeft :
      (AlgebraicGeometry.tilde.functor (CommRingCat.of A)).IsLeftAdjoint :=
    (AlgebraicGeometry.tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  let hTildeZero :
      (AlgebraicGeometry.tilde.functor (CommRingCat.of A)).PreservesZeroMorphisms :=
    @Functor.preservesZeroMorphisms_of_isLeftAdjoint _ _ _ _ _ _
      (AlgebraicGeometry.tilde.functor (CommRingCat.of A)) hTildeLeft
  let hTildeCoproducts :
      PreservesColimitsOfShape (Discrete WalkingPair)
        (AlgebraicGeometry.tilde.functor (CommRingCat.of A)) :=
    (AlgebraicGeometry.tilde.adjunction
      (R := CommRingCat.of A)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  let hTildeBiproducts :
      PreservesBinaryBiproducts
        (AlgebraicGeometry.tilde.functor (CommRingCat.of A)) :=
    @preservesBinaryBiproducts_of_preservesBinaryCoproducts
      _ _ _ _ _ _ (AlgebraicGeometry.tilde.functor (CommRingCat.of A))
        hTildeZero hTildeCoproducts
  @Functor.additive_of_preservesBinaryBiproducts
    _ _ _ _ _ _ (AlgebraicGeometry.tilde.functor (CommRingCat.of A))
      inferInstance hTildeZero hTildeBiproducts

end AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

end
