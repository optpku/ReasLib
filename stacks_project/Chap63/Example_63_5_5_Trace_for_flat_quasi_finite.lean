/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Trace.FiberWeight
import StacksCheckRecall

/-!
# Trace for flat quasi-finite morphisms

Canonical positive fibre weights give functorial derived traces compatible
with arbitrary base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

/- Example 63.5.5 (Trace for flat quasi-finite) (1): The canonical fibre weight is the local closed-fibre
length times the finite inseparable residue-field degree. -/

/- Example 63.5.5 (Trace for flat quasi-finite) (2): The canonical fibre weight is a positive weighting
for a flat, locally quasi-finite, locally finitely presented morphism. -/

/- Example 63.5.5 (Trace for flat quasi-finite) (3): The canonical derived trace is a morphism
`f_! f⁻¹ K ⟶ K` for every derived étale sheaf of `Λ`-modules. -/

section Derived

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [LocallyQuasiFinite f] [LocallyOfFinitePresentation f] [Flat f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

variable (Λ : Type u) [CommRing Λ]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [X.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (smallEtalePullback f).op]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]

/- Example 63.5.5 (Trace for flat quasi-finite) (4): The derived trace is functorial in `K`. -/

variable {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)
variable [Flat f'] [LocallyQuasiFinite f'] [LocallyOfFinitePresentation f']
variable [HasSheafify Y'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y'.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [X'.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y'.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [HasWeakSheafify X'.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify Y'.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify Y'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X'.smallEtaleTopology AddCommGrpCat.{u}]
variable [Y'.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [X'.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback g).op.HasLeftKanExtension P]
variable [∀ P : Y'.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f').op.HasLeftKanExtension P]
variable [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback g').op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback (f' ≫ g)).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback (g' ≫ f)).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback g).op.HasLeftKanExtension P]
variable [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback g').op.HasLeftKanExtension P]
variable [∀ P : Y'.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback f').op.HasLeftKanExtension P]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (smallEtalePullback g).op]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (smallEtalePullback g').op]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (smallEtalePullback f').op]
variable [∀ U : X'.Etale,
  HasWeakSheafify (X'.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ U : Y'.Etale,
  HasWeakSheafify (Y'.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ))]

/- Example 63.5.5 (Trace for flat quasi-finite) (5): The derived trace commutes with arbitrary cartesian
base change and uses the canonical fibre weight of the new morphism. -/

end Derived

/- Example 63.5.5 (Trace for flat quasi-finite) (6): Flatness is preserved by arbitrary base change. -/
@[stacks 0GKI] #check (CategoryTheory.MorphismProperty.of_isPullback (P := @Flat) :
  ∀ {Y' X X' Y : Scheme.{u}} {g : Y' ⟶ Y} {f : X ⟶ Y}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'},
    IsPullback g' f' f g → Flat f → Flat f')

/- Example 63.5.5 (Trace for flat quasi-finite) (7): Local quasi-finiteness is preserved by arbitrary base change. -/
@[stacks 0GKI] #check (CategoryTheory.MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) :
  ∀ {Y' X X' Y : Scheme.{u}} {g : Y' ⟶ Y} {f : X ⟶ Y}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'},
    IsPullback g' f' f g → LocallyQuasiFinite f → LocallyQuasiFinite f')

/- Example 63.5.5 (Trace for flat quasi-finite) (8): Local finite presentation is preserved by arbitrary base change. -/
@[stacks 0GKI] #check (CategoryTheory.MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) :
  ∀ {Y' X X' Y : Scheme.{u}} {g : Y' ⟶ Y} {f : X ⟶ Y}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'},
    IsPullback g' f' f g → LocallyOfFinitePresentation f → LocallyOfFinitePresentation f')

/- Example 63.5.5 (Trace for flat quasi-finite) (9): The canonical fibre weight restricts to the canonical
weighting of the base change. -/

end
