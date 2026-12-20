/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Pretopology
public import ReasLib.AlgebraicGeometry.Scheme.Size
public import ReasLib.AlgebraicGeometry.Scheme.VonNeumann
public import ReasLib.SetTheory.Cardinal.Bound
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Map
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Equivalence
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over

/-!
# Chosen presentations of big scheme sites

A chosen presentation records a small category of schemes, selected objects and
covering families, and a pretopology whose coverings are represented by covers
for a fixed precoverage on schemes.

These local laws are also useful without the object closure of a big site.
`SchAlphaBigSite` adds an explicit comparison with the category `Sch_α` of
Stacks, Tag 000J; it is the presentation used by the Chapter 34 definitions.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- A property of a covering class whose individual cover sources all satisfy
the ordinary big-site size bound. Zariski coverings satisfy this property;
arbitrary étale and pro-étale coverings do not. -/
class Scheme.HasBoundedCoverSources (P : Precoverage Scheme.{u}) : Prop where
  source_size_le_bound :
    ∀ {T : Scheme.{u}} (𝒰 : Scheme.Cover.{u} P T) (i : 𝒰.I₀),
      (𝒰.X i).size ≤ Cardinal.countableSuccBound T.size

namespace ChosenBigSite

variable {P : Precoverage Scheme.{u}}

end ChosenBigSite

namespace Scheme

/-- An explicit comparison with the native `Sch_α` category. The natural
isomorphism makes the comparison respect the underlying schemes. -/
structure SchAlphaPresentation (C : Cat.{u, v}) (F : C ⥤ Scheme.{u}) where
  /-- The level of the von Neumann hierarchy. -/
  ordinal : Ordinal.{u}
  /-- The comparison with the full category of schemes at this level. -/
  equivalence : C ≌ (vonNeumannStage ordinal).FullSubcategory
  /-- The comparison agrees with the scheme functor. -/
  toSchemeIso : equivalence.functor ⋙ (vonNeumannStage ordinal).ι ≅ F

/-- The level in a comparison is one supplied by Stacks, Tag 000J. The existing
closure predicate includes empty diagrams and all countable diagrams, with
countable object and morphism sets. -/
def SchAlphaPresentation.IsValid {C : Cat.{u, v}} {F : C ⥤ Scheme.{u}}
    (M : SchAlphaPresentation C F) : Prop :=
  Order.IsSuccLimit M.ordinal ∧ IsSmallBoundClosed (vonNeumannStage M.ordinal)

namespace SchAlphaPresentation

/-- Existence of countable limits is detected in schemes through the actual
`Sch_α` comparison. This includes the empty diagram. -/
theorem hasLimit_iff {C : Cat.{u, v}} {F : C ⥤ Scheme.{u}}
    (M : SchAlphaPresentation C F) (hM : M.IsValid)
    {J : Type} [SmallCategory J] [CountableCategory J] (K : J ⥤ C) :
    Limits.HasLimit K ↔ Limits.HasLimit (K ⋙ F) := by
  have hK : Limits.HasLimit K ↔ Limits.HasLimit (K ⋙ M.equivalence.functor) :=
    ⟨fun _ ↦ Adjunction.hasLimit_comp_equivalence K M.equivalence.functor,
      fun _ ↦ Adjunction.hasLimit_of_comp_equivalence K M.equivalence.functor⟩
  exact hK.trans ((hM.2.hasLimit_iff _).trans
    (Limits.hasLimit_iff_of_iso
      (Functor.associator K M.equivalence.functor _ ≪≫
        Functor.isoWhiskerLeft K M.toSchemeIso)))

/-- Existence of countable colimits is detected in schemes through the actual
`Sch_α` comparison. This includes the empty diagram. -/
theorem hasColimit_iff {C : Cat.{u, v}} {F : C ⥤ Scheme.{u}}
    (M : SchAlphaPresentation C F) (hM : M.IsValid)
    {J : Type} [SmallCategory J] [CountableCategory J] (K : J ⥤ C) :
    Limits.HasColimit K ↔ Limits.HasColimit (K ⋙ F) := by
  have hK : Limits.HasColimit K ↔ Limits.HasColimit (K ⋙ M.equivalence.functor) :=
    ⟨fun _ ↦ Adjunction.hasColimit_comp_equivalence K M.equivalence.functor,
      fun _ ↦ Adjunction.hasColimit_of_comp_equivalence K M.equivalence.functor⟩
  exact hK.trans ((hM.2.hasColimit_iff _).trans
    (Limits.hasColimit_iff_of_iso
      (Functor.associator K M.equivalence.functor _ ≪≫
        Functor.isoWhiskerLeft K M.toSchemeIso)))

/-- The comparison with schemes preserves countable limits when they exist. -/
theorem preservesLimitsOfShape {C : Cat.{u, v}} {F : C ⥤ Scheme.{u}}
    (M : SchAlphaPresentation C F) (hM : M.IsValid)
    (J : Type) [SmallCategory J] [CountableCategory J] :
    Limits.PreservesLimitsOfShape J F := by
  letI : Limits.PreservesLimitsOfShape J (vonNeumannStage M.ordinal).ι := {
    preservesLimit := fun {K} ↦ Limits.PreservesLimit.mk' fun hK ↦ by
      letI := hK
      haveI := (hM.2.hasLimit_iff K).mp hK
      haveI := hM.2.isIso_limit_post K
      exact preservesLimit_of_isIso_post _ _ }
  exact Limits.preservesLimitsOfShape_of_natIso M.toSchemeIso

/-- The comparison with schemes preserves countable colimits when they exist. -/
theorem preservesColimitsOfShape {C : Cat.{u, v}} {F : C ⥤ Scheme.{u}}
    (M : SchAlphaPresentation C F) (hM : M.IsValid)
    (J : Type) [SmallCategory J] [CountableCategory J] :
    Limits.PreservesColimitsOfShape J F := by
  letI : Limits.PreservesColimitsOfShape J (vonNeumannStage M.ordinal).ι := {
    preservesColimit := fun {K} ↦ Limits.PreservesColimit.mk' fun hK ↦ by
      letI := hK
      haveI := (hM.2.hasColimit_iff K).mp hK
      haveI := hM.2.isIso_colimit_post K
      exact preservesColimit_of_isIso_post _ _ }
  exact Limits.preservesColimitsOfShape_of_natIso M.toSchemeIso

/-- An anchored carrier represents the terminal scheme. In particular it
cannot be empty, even when no seed schemes were selected. -/
theorem exists_iso_specZ {C : Cat.{u, v}} {F : C ⥤ Scheme.{u}}
    (M : SchAlphaPresentation C F) (hM : M.IsValid) :
    ∃ X : C, Nonempty (F.obj X ≅ Spec (CommRingCat.of (ULift.{u} ℤ))) := by
  haveI : Limits.HasTerminal C :=
    ⟨fun K ↦ (M.hasLimit_iff hM K).mpr inferInstance⟩
  letI := M.preservesLimitsOfShape hM (Discrete PEmpty)
  exact ⟨Limits.terminal C,
    ⟨(Limits.IsTerminal.isTerminalObj F _ Limits.terminalIsTerminal).uniqueUpToIso
      specULiftZIsTerminal⟩⟩

/-- Empty carriers cannot carry a valid `Sch_α` comparison. -/
theorem nonempty {C : Cat.{u, v}} {F : C ⥤ Scheme.{u}}
    (M : SchAlphaPresentation C F) (hM : M.IsValid) : Nonempty C := by
  let K := Functor.empty.{0} (vonNeumannStage M.ordinal).FullSubcategory
  haveI : Limits.HasColimit K := (hM.2.hasColimit_iff K).mpr inferInstance
  exact ⟨M.equivalence.inverse.obj (Limits.colimit K)⟩

end SchAlphaPresentation

end Scheme

namespace SchAlphaBigSite

/-- Pullbacks in the native `Sch_α` category follow from its countable-limit
closure, rather than an extra choice of scheme objects. -/
theorem stageHasPullbacks (α : Ordinal.{u})
    (hα : Scheme.IsSmallBoundClosed (Scheme.vonNeumannStage α)) :
    Limits.HasPullbacks (Scheme.vonNeumannStage α).FullSubcategory where
  has_limit K := (hα.hasLimit_iff K).mpr inferInstance

/-- Small fppf covering families on the actual `Sch_α` category. No
representative of an arbitrary ambient cover source is chosen. -/
def stageFppfCovering (α : Ordinal.{u})
    {X : (Scheme.vonNeumannStage α).FullSubcategory} (R : Presieve X) : Prop :=
  ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage X.obj,
    R.map (Scheme.vonNeumannStage α).ι = Presieve.ofArrows 𝒰.X 𝒰.f

/-- Smallness of the carrier makes its fppf covering families exactly the
families whose images cover in schemes. -/
theorem stageFppfCovering_iff (α : Ordinal.{u})
    (hsmall : ObjectProperty.Small.{u} (Scheme.vonNeumannStage α))
    {X : (Scheme.vonNeumannStage α).FullSubcategory} (R : Presieve X) :
    stageFppfCovering α R ↔
      R.map (Scheme.vonNeumannStage α).ι ∈ Scheme.fppfPrecoverage X.obj := by
  constructor
  · rintro ⟨𝒰, h𝒰⟩
    rw [h𝒰]
    exact 𝒰.mem₀
  · intro hR
    letI := hsmall
    let e := (equivShrink.{u} R.uncurry).symm
    have hR' : R = Presieve.ofArrows (fun i : R.uncurry ↦ i.1.1)
        (fun i ↦ i.1.2) := by
      apply le_antisymm
      · intro Y f hf
        exact .mk (⟨⟨Y, f⟩, hf⟩ : R.uncurry)
      · rintro Y f ⟨i⟩
        exact i.2
    have heq : R = Presieve.ofArrows (fun i ↦ (e i).1.1) (fun i ↦ (e i).1.2) :=
      hR'.trans (Presieve.ofArrows_comp_eq_of_surjective _ e.surjective).symm
    refine ⟨{
      I₀ := Shrink.{u} R.uncurry
      X := fun i ↦ (e i).1.1.obj
      f := fun i ↦ (Scheme.vonNeumannStage α).ι.map (e i).1.2
      mem₀ := ?_ }, ?_⟩
    · change Presieve.ofArrows _ _ ∈ Scheme.fppfPrecoverage X.obj
      simpa only [heq, Presieve.map_ofArrows, ObjectProperty.ι_obj] using hR
    · exact (congrArg (Presieve.map (Scheme.vonNeumannStage α).ι) heq).trans
        (Presieve.map_ofArrows _)

/-- The fppf pretopology with its actual small covering families on `Sch_α`.
Only the site laws are proof obligations; the covering predicate is explicit. -/
def stageFppfPretopology (α : Ordinal.{u})
    (hα : Scheme.IsSmallBoundClosed (Scheme.vonNeumannStage α)) :
    @Pretopology (Scheme.vonNeumannStage α).FullSubcategory _
      (stageHasPullbacks α hα) := by
  letI := stageHasPullbacks α hα
  letI : Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (Scheme.vonNeumannStage α).ι := {
    preservesLimit := fun {K} ↦ Limits.PreservesLimit.mk' fun hK ↦ by
      letI := hK
      haveI := (hα.hasLimit_iff K).mp hK
      haveI := hα.isIso_limit_post K
      exact preservesLimit_of_isIso_post _ _ }
  letI : Scheme.fppfPrecoverage.HasIsos := by
    constructor
    intro X Y f hf
    exact Scheme.zariskiPrecoverage_le_fppfPrecoverage _
      (Precoverage.mem_coverings_of_isIso (J := Scheme.zariskiPrecoverage) f)
  let J := (Scheme.fppfPrecoverage.comap (Scheme.vonNeumannStage α).ι).toPretopology
  exact {
    coverings := fun _ ↦ {R | stageFppfCovering α R}
    has_isos := fun {_ _} f _ ↦ (stageFppfCovering_iff α hα.small _).mpr (J.has_isos f)
    pullbacks := fun {_ _} f R hR ↦ (stageFppfCovering_iff α hα.small _).mpr
      (J.pullbacks f R ((stageFppfCovering_iff α hα.small R).mp hR))
    transitive := fun {_} R Ti hR hTi ↦ (stageFppfCovering_iff α hα.small _).mpr
      (J.transitive R Ti ((stageFppfCovering_iff α hα.small R).mp hR)
        (fun {_} f hf ↦ (stageFppfCovering_iff α hα.small _).mp (hTi f hf))) }

end SchAlphaBigSite

end AlgebraicGeometry
