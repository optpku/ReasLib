/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.CategoryTheory.Sites.Over.Adjunction
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.ZMod
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.CategoryTheory.Functor.Lift.AddCommGrp
import Mathlib.Tactic.CrossRefAttribute

/-!
# Small-to-big étale pushforward comparisons

Canonical mates identifying small étale direct images with big étale direct images after
`π⁻¹`, at the level of sheaves of sets and of derived categories of abelian and `ZMod n`
coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom
open CategoryTheory.Sheaf
open scoped MorphismOfTopoiIn

noncomputable section

universe w u v

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

variable {S T : Scheme.{u}}

section
variable {f : T ⟶ S}

end

variable (f : T ⟶ S)

/-- Site-level identification of the two paths around the small/big étale square, using
`MorphismProperty.Over.pullbackCompForgetIso` and identity reindexing on slices. -/
noncomputable def smallBigRelocalizationSiteIso :
    smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T) ≅
      relocalizationFunctor (𝟙 S) ⋙ Over.pullback f :=
  (Functor.associator (smallEtalePullback f)
      (MorphismProperty.Over.forget (@Etale) ⊤ T) (Over.map (𝟙 T))).symm ≪≫
    Functor.isoWhiskerRight
      (MorphismProperty.Over.pullbackCompForgetIso (P := @Etale) (Q := ⊤) f)
      (Over.map (𝟙 T)) ≪≫
    Functor.associator
      (MorphismProperty.Over.forget (@Etale) ⊤ S) (Over.pullback f) (Over.map (𝟙 T)) ≪≫
    Functor.isoWhiskerLeft (MorphismProperty.Over.forget (@Etale) ⊤ S)
      (Functor.isoWhiskerLeft (Over.pullback f) (Over.mapId T) ≪≫
        Functor.rightUnitor (Over.pullback f)) ≪≫
    Functor.isoWhiskerLeft (MorphismProperty.Over.forget (@Etale) ⊤ S)
      ((Functor.leftUnitor (Over.pullback f)).symm ≪≫
        Functor.isoWhiskerRight (Over.mapId S).symm (Over.pullback f)) ≪≫
    (Functor.associator (MorphismProperty.Over.forget (@Etale) ⊤ S)
      (Over.map (𝟙 S)) (Over.pullback f)).symm

section TypeSheaves

variable [HasSheafify T.smallEtaleTopology (Type (u + 1))]
variable [HasSheafify S.smallEtaleTopology (Type (u + 1))]

end TypeSheaves

/-- Inverse image of abelian sheaves along the big étale morphism of `f`. -/
noncomputable abbrev bigAbelianInverseImage :
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} ⥤
      Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  Scheme.etaleTopology.overMapPullback AddCommGrpCat.{u} f

section AbelianSheaves

variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify T.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}]
variable [HasSheafify (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u}]
variable [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
    (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
variable [∀ P : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
    (relocalizationFunctor (𝟙 T)).op.HasLeftKanExtension P]
variable [∀ P : (Over T)ᵒᵖ ⥤ AddCommGrpCat.{u},
    (Over.map f).op.HasPointwiseRightKanExtension P]

section AbelianDerived

variable [PreservesFiniteLimits (bigAbelianInverseImage f)]
variable [PreservesFiniteColimits (bigAbelianInverseImage f)]
variable [(abelianPushforwardAlong f).Additive]

variable [HasDerivedCategory.{w} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w}
    (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w}
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]

/-- Exact inverse image along the big étale morphism of `f`. -/
noncomputable abbrev bigEtaleExact :
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} ⥤ₑ
      Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  ExactFunctor.of (bigAbelianInverseImage f)

section PlusDerived

variable [EnoughInjectives (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [EnoughInjectives
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]

variable [(abelianPushforwardAlong f).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}))]

end PlusDerived

section UnboundedDerived

variable [IsGrothendieckAbelian (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]

/-- Unbounded derived inverse image along the big étale morphism of `f`. -/
noncomputable abbrev unboundedBigInverseImage :
    DerivedCategory
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) ⥤
      DerivedCategory
        (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
  (bigEtaleExact f).mapDerivedCategory

end UnboundedDerived

end AbelianDerived

end AbelianSheaves

/-- Inverse image of `ZMod n`-module sheaves along the big étale morphism of `f`. -/
noncomputable abbrev zmodBigInverseImage (n : ℕ) :
    Sheaf (S.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)) ⥤
      Sheaf (T.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)) :=
  Scheme.etaleTopology.overMapPullback (ModuleCat.{u} (ZMod n)) f

end AlgebraicGeometry.Scheme.Etale.SmallToBig

end

end
