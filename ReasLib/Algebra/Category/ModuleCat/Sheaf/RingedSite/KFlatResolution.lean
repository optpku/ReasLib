/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.BoundedAbove
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso

/-!
# K-flat resolutions on a ringed site

Complexes of modules over a commutative ring sheaf admit termwise epimorphic K-flat resolutions
with flat terms.  The final declaration connects this geometric existence theorem to the generic
localizer-resolution interface used by monoidal derived localization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.KFlat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}
section Canonical

variable [UnivLE.{max u v, w}]

private theorem presheafAugmentation_epi
    (G : CochainComplex (PresheafOfModules.{w} (ringSheaf J O).obj) ℤ) (n : ℤ) :
    Epi ((PresheafOfModules.CellReplacement.augmentation G).f n) := by
  apply PresheafOfModules.epi_of_surjective
  intro U x
  let c : PresheafOfModules.CellReplacement.Cell
      (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1) U :=
    { x := (G.d n (n + 1)).app U x
      y := 0
      dx := by
        change ((G.d n (n + 1) ≫ G.d (n + 1) ((n + 1) + 1)).app U) x = 0
        rw [G.d_comp_d]
        rfl
      dy := by simp }
  let y := (biprod.inr : _ ⟶
    PresheafOfModules.CellReplacement.nextTerm
      (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1)).app U
        (ModuleCat.freeMk c)
  let c' : PresheafOfModules.CellReplacement.Cell
      (PresheafOfModules.CellReplacement.stage G 1).augmentation n U :=
    { x := x
      y := y
      dx := by
        exact (PresheafOfModules.CellReplacement.augmentation_generator
          (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1) U c).symm
      dy := by
        dsimp [y, PresheafOfModules.CellReplacement.stage,
          PresheafOfModules.CellReplacement.Stage.next,
          PresheafOfModules.CellReplacement.nextComplex]
        rw [CochainComplex.of_d]
        change ((biprod.inr ≫
          PresheafOfModules.CellReplacement.nextDifferential
            (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1)).app U)
              (ModuleCat.freeMk c) = 0
        unfold PresheafOfModules.CellReplacement.nextDifferential
        rw [biprod.inr_desc]
        change ((biprod.inl :
          (PresheafOfModules.CellReplacement.seed G).complex.X ((n + 1) + 1) ⟶
          PresheafOfModules.CellReplacement.nextTerm
            (PresheafOfModules.CellReplacement.seed G).augmentation ((n + 1) + 1)).app U)
          ((PresheafOfModules.CellReplacement.evaluateY
            (PresheafOfModules.CellReplacement.seed G).augmentation (n + 1)).app U
              (ModuleCat.freeMk c)) = 0
        dsimp only [PresheafOfModules.CellReplacement.evaluateY,
          PresheafOfModules.freeObjDesc]
        erw [ModuleCat.freeDesc_apply]
        exact map_zero _ }
  let z := (biprod.inr : _ ⟶
    PresheafOfModules.CellReplacement.nextTerm
      (PresheafOfModules.CellReplacement.stage G 1).augmentation n).app U
        (ModuleCat.freeMk c')
  refine ⟨((colimit.ι (PresheafOfModules.CellReplacement.diagram G) 2).f n).app U z, ?_⟩
  have h := PresheafOfModules.CellReplacement.stage_augmentation G 2
  have hn := congrArg (fun f => (f.f n).app U) h
  have hx := ConcreteCategory.congr_hom hn z
  exact hx.trans (PresheafOfModules.CellReplacement.augmentation_generator
    (PresheafOfModules.CellReplacement.stage G 1).augmentation n U c')

private theorem additiveSheafify : HasSheafify J AddCommGrpCat.{w} := by
  have : PreservesFilteredColimitsOfSize.{max u v, max u v}
      (CategoryTheory.forget AddCommGrpCat.{w}) :=
    preservesFilteredColimitsOfSize_of_univLE (CategoryTheory.forget AddCommGrpCat.{w})
  infer_instance

end Canonical

variable [UnivLE.{max u v, z}]

variable [Abelian (ringedSiteModuleCategory.{u, v, z, w} J O)]
variable [CategoryWithHomology (ringedSiteModuleCategory.{u, v, z, w} J O)]
variable [MonoidalCategory (ringedSiteModuleCategory.{u, v, z, w} J O)]
variable [MonoidalPreadditive (ringedSiteModuleCategory.{u, v, z, w} J O)]

namespace TermwiseFlat

end TermwiseFlat

end SheafOfModules.RingedSite.KFlat
