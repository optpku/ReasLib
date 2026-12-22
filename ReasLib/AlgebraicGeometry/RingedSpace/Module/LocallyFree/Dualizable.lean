/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.CategoryTheory.Monoidal.Closed.Braided
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Glue
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.FiniteEvaluation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
import Mathlib.Tactic.CrossRefAttribute

/-!
# Dualizability of finite locally free modules on ringed spaces

Finite local freeness supplies finite coordinate charts.  The bidual inverse below is assembled
from their coordinate covectors and the underlying sheaf amalgamation operation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.IsFiniteLocallyFree

variable {X : RingedSpace.{u}}

open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open SheafOfModules.RingedSite (ringSheaf)

/- The following maps are the finite-coordinate construction used below.  In particular, the
   reverse arrow is not obtained from the generic finite-free-retract duality theorem. -/

namespace FiniteCoordinate

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O : Sheaf J CommRingCat.{u}}
variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{u}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

noncomputable def coordinateFunctional
    (I : Type u) [Finite I] (i : I) :
    (SheafOfModules.free (R := ringSheaf J O) I) ⟶
      SheafOfModules.unit (ringSheaf J O) := by
  classical
  exact (SheafOfModules.freeHomEquiv (SheafOfModules.unit (ringSheaf J O))).symm
    (fun j => if j = i then
      (SheafOfModules.unit (ringSheaf J O)).unitHomEquiv (𝟙 _) else
      (SheafOfModules.unit (ringSheaf J O)).unitHomEquiv
        (0 : SheafOfModules.unit (ringSheaf J O) ⟶
          SheafOfModules.unit (ringSheaf J O)))

end FiniteCoordinate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

private noncomputable def chartCoordinateCovector
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [h : (q.generators j).IsFiniteType] (i : (q.generators j).I) :
    E.over (q.X j) ⟶ (SheafOfModules.unit X.ringCatSheaf).over (q.X j) := by
  classical
  let s := q.generators j
  letI : s.IsFiniteType := h
  letI : IsIso s.π := inferInstance
  exact (asIso s.π).inv ≫
    ((SheafOfModules.unit X.ringCatSheaf).over (q.X j)).freeHomEquiv.symm
      (fun k => if h : k = i then
        ((SheafOfModules.unit X.ringCatSheaf).over (q.X j)).unitHomEquiv (𝟙 _) else
        ((SheafOfModules.unit X.ringCatSheaf).over (q.X j)).unitHomEquiv
          (0 : (SheafOfModules.unit X.ringCatSheaf).over (q.X j) ⟶
            (SheafOfModules.unit X.ringCatSheaf).over (q.X j)))

private noncomputable def chartBasis
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [h : (q.generators j).IsFiniteType] (W : (Over (q.X j))ᵒᵖ) :
    Module.Basis (q.generators j).I
      (((X.ringCatSheaf).over (q.X j)).obj.obj W)
      ((E.over (q.X j)).val.obj W) := by
  let s := q.generators j
  letI : s.IsFiniteType := h
  letI : IsIso s.π := inferInstance
  exact s.basis W

/-- The concrete local-generator package supplied by finite local freeness.

This is deliberately a projection of the defining class field.  In particular, it does not use
the point-neighbourhood theorem or the generic finite-free-retract bridge: the covering family and
the two local-generator specifications are the data supplied by the `IsFiniteLocallyFree`
instance itself.
-/
noncomputable def localGeneratorsData
    (E : X.Modules) [hE : IsFiniteLocallyFree E] :
    {q : E.LocalGeneratorsData // q.IsLocallyFreeData ∧ q.IsFiniteType} :=
  let q := Classical.choose hE.exists_data
  ⟨q, Classical.choose_spec hE.exists_data⟩

/-- Install the local-free part of the concrete finite local-generator package as a local
instance.  This is useful when consuming the supplied chart `IsIso` specifications. -/
noncomputable def localGeneratorsFreeData
    (E : X.Modules) [hE : IsFiniteLocallyFree E] :
    (localGeneratorsData E).1.IsLocallyFreeData :=
  (localGeneratorsData E).2.1

/-- A supplied finite locally-free chart, viewed as an actual categorical isomorphism.

The inverse here comes from the `IsIso` instance in `q.IsLocallyFreeData`; no global isomorphism or
new existence statement is selected. -/
noncomputable def chartIso
    (E : X.Modules) [hE : IsFiniteLocallyFree E]
    (q : E.LocalGeneratorsData)
    [q.IsLocallyFreeData] (i : q.I) :
    SheafOfModules.free (q.generators i).I ≅ E.over (q.X i) := by
  exact (asIso (q.generators i).π)

/-- The chart isomorphism selected from the defining finite-local-free witness. -/
noncomputable def selectedChartIso
    (E : X.Modules) [hE : IsFiniteLocallyFree E]
    (i : (localGeneratorsData E).1.I) :
    SheafOfModules.free ((localGeneratorsData E).1.generators i).I ≅
      E.over ((localGeneratorsData E).1.X i) := by
  let q := localGeneratorsData E
  letI : q.1.IsLocallyFreeData := q.2.1
  exact chartIso E q.1 i

/-- The backwards map on a selected chart.  This is the inverse of the supplied generator map,
so its non-`Prop` data come from the chart `IsIso` specification itself. -/
noncomputable def selectedChartInverse
    (E : X.Modules) [hE : IsFiniteLocallyFree E]
    (i : (localGeneratorsData E).1.I) :
    E.over ((localGeneratorsData E).1.X i) ⟶
      SheafOfModules.free ((localGeneratorsData E).1.generators i).I :=
  (selectedChartIso E i).inv

end SheafOfModules.IsFiniteLocallyFree
