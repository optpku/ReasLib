/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Koszul
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IntegerModules
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale
public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn
public import ReasLib.CategoryTheory.Filtration.GradedPiece.Comparison
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Total.Projection

/-!
# Hom-bicomplex comparison from the alternating Čech complex to derived sections

For a surjective étale morphism `f : U ⟶ X` and an injective resolution of an abelian
étale sheaf `F`, the bicomplex `Hom(K^p, I^q)` supplies the canonical maps from the
alternating Čech complex and from `Γ(X, I^•)` to the total complex in `D(Ab)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open HomologicalComplex HomologicalComplex₂ Opposite ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- A chosen injective resolution of an abelian étale sheaf. -/
noncomputable def chosenInjectiveResolution {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    [hAb : Abelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [hF : HasInjectiveResolution F] :
    InjectiveResolution F := by
  let canonicalZero : HasZeroMorphisms
      (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) := inferInstance
  let abelianZero : HasZeroMorphisms
      (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hAb.toPreadditive
  have hzero : canonicalZero = abelianZero := HasZeroMorphisms.ext _ _
  let adaptedHypothesis := Eq.mp
    (congrArg (fun z ↦ @HasInjectiveResolution _ _ _ z F) hzero) hF
  exact Eq.mp (congrArg (fun z ↦ @InjectiveResolution _ _ _ z F) hzero.symm)
    (@CategoryTheory.injectiveResolution _ _ hAb F adaptedHypothesis)

/-- An injective resolution of `F`, extended by zero from `ℕ` to `ℤ`. -/
noncomputable def injectiveCocomplexExtend {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    [Abelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [HasInjectiveResolution F] :
    CochainComplex (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) ℤ :=
  (chosenInjectiveResolution F).cocomplex.extend embeddingUpNat

/-- Global sections of the extended injective resolution. -/
noncomputable def injectiveGammaComplex {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    [Abelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [HasInjectiveResolutions (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [HasInjectiveResolution F] :
    CochainComplex AddCommGrpCat.{u + 1} ℤ :=
  ((globalSections X).mapHomologicalComplex (up ℤ)).obj (injectiveCocomplexExtend F)

/-- The extended injective resolution, as a cochain map from `F` concentrated in degree zero. -/
noncomputable def injectiveResolution_ι_extend {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    [Abelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [HasInjectiveResolutions (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [HasInjectiveResolution F] :
    ((CochainComplex.single₀
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})).obj F).extend embeddingUpNat ⟶
      injectiveCocomplexExtend F :=
  HomologicalComplex.extendMap (chosenInjectiveResolution F).ι embeddingUpNat

/-- Extending the degree-zero complex of `F` recovers the single complex in degree zero on `ℤ`. -/
noncomputable def singleZeroExtendIso {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    [Preadditive (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})] :
    ((CochainComplex.single₀
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})).obj F).extend embeddingUpNat ≅
      (HomologicalComplex.single
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (up ℤ) 0).obj F :=
  HomologicalComplex.extendSingleIso embeddingUpNat F 0 0 rfl

/-- The comparison `F[0] ⟶ I^•` in unbounded cochain complexes. -/
noncomputable def singleToInjectiveCocomplexExtend {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    [Abelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [HasInjectiveResolutions (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [HasInjectiveResolution F] :
    (HomologicalComplex.single
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (up ℤ) 0).obj F ⟶
      injectiveCocomplexExtend F :=
  (singleZeroExtendIso F).inv ≫ injectiveResolution_ι_extend F

end AlgebraicGeometry.AlgebraicSpace
