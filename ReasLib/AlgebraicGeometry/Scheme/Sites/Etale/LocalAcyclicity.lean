/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.VanishingCycles
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Étale coefficients for local acyclicity

For a scheme `X`, `constZModEtale X n` is the constant abelian sheaf with
value `ℤ/nℤ` on the small étale site of `X`.
The construction `etaleSheafInDegreeZero` places an abelian étale sheaf in
cohomological degree zero in the derived category used for étale vanishing cycles.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

@[expose] public noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

open EtaleVanishingCycles

/-- The actual constant abelian étale sheaf with value ℤ/nℤ. -/
def constZModEtale (X : Scheme.{u}) (n : ℕ) : Coefficients X :=
  let hSheafify : HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} := by
    let hcolim : ∀ U : X.Etale,
        PreservesColimitsOfShape (X.smallEtaleTopology.Cover U)ᵒᵖ
          (CategoryTheory.forget AddCommGrpCat.{u + 1}) := fun U ↦
      @PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) inferInstance _ _
        (@isFiltered_op_of_isCofiltered _ _
          (isCofiltered_of_semilatticeInf_nonempty (X.smallEtaleTopology.Cover U)))
    exact @HasSheafify.mk' _ _ X.smallEtaleTopology AddCommGrpCat.{u + 1} _ _
      (@plusPlusAdjunction _ _ X.smallEtaleTopology AddCommGrpCat.{u + 1}
        _ _ _ _ _ _ _ _ hcolim _)
      (@preservesFiniteLimits_presheafToSheaf _ _ _ _ _ _ _ _ _ _ _
        hcolim _ _ _ _ _)
  (@constantSheaf _ _ X.smallEtaleTopology AddCommGrpCat.{u + 1} _
    hSheafify.isRightAdjoint).obj (AddCommGrpCat.of (ULift.{u + 1} (ZMod n)))

/-- Regard an abelian étale sheaf as a derived object concentrated in degree zero. -/
abbrev etaleSheafInDegreeZero {X : Scheme.{u}} (F : Coefficients X) : Complexes X :=
  let hSheafify : HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} := by
    let hcolim : ∀ U : X.Etale,
        PreservesColimitsOfShape (X.smallEtaleTopology.Cover U)ᵒᵖ
          (CategoryTheory.forget AddCommGrpCat.{u + 1}) := fun U ↦
      @PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) inferInstance _ _
        (@isFiltered_op_of_isCofiltered _ _
          (isCofiltered_of_semilatticeInf_nonempty (X.smallEtaleTopology.Cover U)))
    exact @HasSheafify.mk' _ _ X.smallEtaleTopology AddCommGrpCat.{u + 1} _ _
      (@plusPlusAdjunction _ _ X.smallEtaleTopology AddCommGrpCat.{u + 1}
        _ _ _ _ _ _ _ _ hcolim _)
      (@preservesFiniteLimits_presheafToSheaf _ _ _ _ _ _ _ _ _ _ _
        hcolim _ _ _ _ _)
  (@DerivedCategory.singleFunctor (Coefficients X) _
    (@sheafIsAbelian _ _ AddCommGrpCat.{u + 1} _ _ X.smallEtaleTopology hSheafify) _ 0).obj F

end AlgebraicGeometry.Scheme
