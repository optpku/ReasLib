/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients

/-! # Sheafification on the small étale site of an algebraic space

For commutative rings the plus-plus adjunction supplies a left adjoint to
the inclusion of sheaves. For additive groups the criterion for morphisms
comes from the general theorem for sites in the same universes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Weak sheafification of lifted commutative ring sheaves on the small étale site. -/
theorem smallEtaleTopology_hasWeakSheafify_commRingCat_succ (X : AlgebraicSpace S) :
    HasWeakSheafify (smallEtaleTopology X) CommRingCat.{u + 1} := by
  let hcolim : ∀ U : smallEtaleSite X,
      PreservesColimitsOfShape ((smallEtaleTopology X).Cover U)ᵒᵖ
        (CategoryTheory.forget CommRingCat.{u + 1}) := fun U ↦
    @PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
      (CategoryTheory.forget CommRingCat.{u + 1}) inferInstance _ _
      (@isFiltered_op_of_isCofiltered _ _
        (isCofiltered_of_semilatticeInf_nonempty ((smallEtaleTopology X).Cover U)))
  exact (@plusPlusAdjunction _ _ (smallEtaleTopology X) CommRingCat.{u + 1}
    _ _ _ _ _ _ _ _ hcolim _).isRightAdjoint

/-- On the small étale topology of an algebraic space, sheafification equivalences of
abelian sheaves in the morphism universe are the locally bijective morphisms. -/
theorem smallEtaleTopology_wEqualsLocallyBijective_addCommGrpCat
    (X : AlgebraicSpace S) :
    (smallEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  PullbackFactory.CoefficientSheafification.additiveW (smallEtaleTopology X)

end AlgebraicGeometry.AlgebraicSpace
