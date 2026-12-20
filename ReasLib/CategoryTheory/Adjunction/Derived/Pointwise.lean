/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.PointwiseValue
public import ReasLib.CategoryTheory.MorphismProperty.Localization.LeftFractionColimit.Functoriality
public import ReasLib.CategoryTheory.MorphismProperty.Localization.RightFractionColimit.Functoriality
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pointwise derived adjunctions

@stack 0FND

An adjunction `G ⊣ F` identifies the Hom-sets between a pointwise left-derived value of `G`
and a pointwise right-derived value of `F`.  The construction is independent of triangulated
structure: it only uses the two localization systems, their calculi of fractions, and essential
constancy at the two objects in question.

The forward and inverse functions below are explicit.  They use the selected essentially
constant presentations and the concrete left- and right-fraction quotient models; no
equivalence is selected from an existence theorem.  The inverse laws, denominator formula, and
two-variable naturality are proposition-valued proof obligations.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MorphismProperty

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  {F : D ⥤ D'} {G : D' ⥤ D}

namespace Pointwise

namespace Forward

/-- The forward generator map: a right fraction representing a morphism into the selected
right-derived stage is sent across the underived adjunction and the selected stage map to `K`. -/
noncomputable def stage
    (adj : G ⊣ F) (S : MorphismProperty D) (S' : MorphismProperty D') (K : D) (M : D')
    [S'.HasRightCalculusOfFractions]
    [hK : Functor.RightDerived.DefinedAt (F ⋙ S'.Q) S K]
    [hM : Functor.LeftDerived.DefinedAt (G ⋙ S.Q) S' M]
    (V : (MorphismProperty.Over S' ⊤ M)ᵒᵖ) :
    (RightFraction.Localization.homDiagram S' M
      (F.obj hK.stage.left)).obj V →
      (CategoryTheory.Functor.LeftDerived.Value.obj (G ⋙ S.Q) S' M ⟶ S.Q.obj K) :=
  fun φ ↦
    CategoryTheory.Functor.LeftDerived.Value.π (X := M) (G ⋙ S.Q) S' V.unop.hom V.unop.prop ≫
      S.Q.map ((adj.homEquiv V.unop.left
        hK.stage.left).symm φ.down) ≫
      hK.stage.hom

end Forward

namespace Backward

/-- The inverse generator map: a left fraction representing a morphism out of the selected
left-derived stage is sent across the underived adjunction and into the right-derived value. -/
noncomputable def stage
    (adj : G ⊣ F) (S : MorphismProperty D) (S' : MorphismProperty D') (K : D) (M : D')
    [S.HasLeftCalculusOfFractions]
    [hK : Functor.RightDerived.DefinedAt (F ⋙ S'.Q) S K]
    [hM : Functor.LeftDerived.DefinedAt (G ⋙ S.Q) S' M]
    (U : MorphismProperty.Under S ⊤ K) :
    (LeftFraction.Localization.homDiagram S
      (G.obj hM.stage.right) K).obj U →
      ((S'.Q.obj M) ⟶ CategoryTheory.Functor.RightDerived.Value.obj (F ⋙ S'.Q) S K) :=
  fun ψ ↦
    hM.stage.hom ≫
      S'.Q.map (adj.homEquiv hM.stage.right U.right ψ.down) ≫
      CategoryTheory.Functor.RightDerived.Value.ι (X := K) (F ⋙ S'.Q) S U.hom U.prop

end Backward

namespace HomEquiv

/-- A pointwise-derived Hom-equivalence is canonical when it sends every pair of denominator
generators to the morphism obtained from the underived adjunction. -/
@[stacks 0FND]
def IsCanonical
    (adj : G ⊣ F) (S : MorphismProperty D) (S' : MorphismProperty D') (K : D) (M : D')
    [S.HasLeftCalculusOfFractions] [S'.HasRightCalculusOfFractions]
    [Functor.RightDerived.DefinedAt (F ⋙ S'.Q) S K]
    [Functor.LeftDerived.DefinedAt (G ⋙ S.Q) S' M]
    (e : ((S'.Q.obj M) ⟶ CategoryTheory.Functor.RightDerived.Value.obj (F ⋙ S'.Q) S K) ≃
      (CategoryTheory.Functor.LeftDerived.Value.obj (G ⋙ S.Q) S' M ⟶ S.Q.obj K)) : Prop :=
  ∀ {K' : D} {M' : D'} (m : M ⟶ M') (hm : S' m) (k : K ⟶ K') (hk : S k)
      (φ : M' ⟶ F.obj K'),
    e ((Localization.isoOfHom S'.Q S' m hm).hom ≫ S'.Q.map φ ≫
        CategoryTheory.Functor.RightDerived.Value.ι (F ⋙ S'.Q) S k hk) =
      CategoryTheory.Functor.LeftDerived.Value.π (G ⋙ S.Q) S' (𝟙 M) (S'.id_mem M) ≫
        S.Q.map (G.map m ≫ (adj.homEquiv M' K').symm φ) ≫
        (Localization.isoOfHom S.Q S k hk).inv

end HomEquiv

end Pointwise

end CategoryTheory.Adjunction
