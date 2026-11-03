/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open AlgebraicGeometry.Scheme.Hom
open CategoryTheory.Sheaf
open scoped MorphismOfTopoiIn

noncomputable section

universe w u

namespace AlgebraicGeometry.Scheme.Etale
namespace SmallToBig

variable {S T : Scheme.{u}} (f : T ⟶ S)

section Sets

variable [HasSheafify T.smallEtaleTopology (Type (u + 1))]
variable [HasSheafify S.smallEtaleTopology (Type (u + 1))]

/- Lemma 59.99.5 (1): for a proper morphism `f : T ⟶ S` of schemes, the functors
`π_S⁻¹ ∘ f_small,*` and `f_big,* ∘ π_T⁻¹` from sheaves of sets on `T_étale` to sheaves
of sets on `(Sch/S)_étale` are canonically isomorphic via `smallBigPushforwardHom`. -/

end Sets

section Plus

variable [EnoughInjectives (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [EnoughInjectives
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]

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

variable [PreservesFiniteLimits (bigAbelianInverseImage f)]
variable [PreservesFiniteColimits (bigAbelianInverseImage f)]
variable [(abelianPushforwardAlong f).Additive]

variable [HasDerivedCategory.{w} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w}
    (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w}
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
variable [(abelianPushforwardAlong f).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}))]

/- Lemma 59.99.5 (2): for a proper morphism `f : T ⟶ S` and `K` in `D⁺(T_étale)` whose
cohomology sheaves are locally torsion, the canonical mate
`π_S⁻¹ Rf_small,* K ⟶ Rf_big,* π_T⁻¹ K` is an isomorphism. -/

end Plus

section ZMod

/- Lemma 59.99.5 (3): for a proper morphism `f : T ⟶ S`, `n ≥ 1`, and `K` in
`D(T_étale, ZMod n)`, the canonical mate `π_S⁻¹ Rf_small,* K ⟶ Rf_big,* π_T⁻¹ K`
is an isomorphism. -/

end ZMod

section Unbounded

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

variable [PreservesFiniteLimits (bigAbelianInverseImage f)]
variable [PreservesFiniteColimits (bigAbelianInverseImage f)]
variable [(abelianPushforwardAlong f).Additive]

variable [HasDerivedCategory.{w} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w}
    (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w}
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]

/- Lemma 59.99.5 (4): if `f : T ⟶ S` is finite, then for every `K` in `D(T_étale)` the
canonical mate `π_S⁻¹ Rf_small,* K ⟶ Rf_big,* π_T⁻¹ K` is an isomorphism. -/

end Unbounded

end SmallToBig
end AlgebraicGeometry.Scheme.Etale

end

end
