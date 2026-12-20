/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Topology.Sheaves.Basis.Comparison
public import ReasLib.Topology.Sheaves.Basis.Algebraic.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf

/-!
# Extension of module sheaves from a topological basis

For a module sheaf on the site induced by a topological basis, this module constructs its extension
to all opens. The scalar action is reconstructed from locally representable families of basis-stalk
elements, retaining the canonical compatibility on basis opens.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open BasisSiteSheaf

noncomputable section

universe u

section

variable {X : TopCat.{u}} {B : Set (Opens X)}
variable [basisFact : Fact (Opens.IsBasis B)]

namespace BasisSiteSheaf

/-- The underlying additive basis sheaf of a sheaf of `𝒪`-modules. -/
public abbrev moduleAddSheaf
    (𝒪 : BasisSiteSheaf RingCat B) (ℱ : SheafOfModules 𝒪) :
    BasisSiteSheaf AddCommGrpCat B :=
  ((SheafOfModules.toSheaf 𝒪).obj ℱ)

/-
  intro y
  let iWV : W ⟶ V :=
    ObjectProperty.homMk (P := fun Z : Opens X ↦ Z ∈ B) (homOfLE hWV)
  have hnat :=
    CategoryTheory.congr_fun
      (BasisSiteSheaf.restrictExtendHom_naturality G basisFact.out (i := iWV.op)) sV
  -- Naturality identifies the restricted extension section with the extension of the restricted
  -- basis section on the smaller basis open.
  calc
    BasisSiteSheaf.stalkComparison G basisFact.out y.1 (t ⟨y.1, hVU (hWV y.2)⟩) =
        (G.extend basisFact.out).presheaf.germ V.1 y.1 (hWV y.2)
          (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op V) sV) := by
          simpa using hsV ⟨y.1, hWV y.2⟩
    _ = (G.extend basisFact.out).presheaf.germ W.1 y.1 y.2
          ((G.extend basisFact.out).presheaf.map iWV.hom.op
            (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op V) sV)) := by
          symm
          simpa [iWV] using
            (G.extend basisFact.out).presheaf.germ_res_apply iWV.hom y.1 y.2
              (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op V) sV)
    _ = (G.extend basisFact.out).presheaf.germ W.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op W)
            (G.presheaf.map iWV.op sV)) := by
          simpa [iWV] using congrArg
            ((G.extend basisFact.out).presheaf.germ W.1 y.1 y.2) hnat.symm
-/

/-
  letI : Functor.Final (basisOpenNhdsToOpenNhds B y.1).op :=
    basisOpenNhdsToOpenNhds_final basisFact.out y.1
  let j : (BasisOpenNhds B y.1)ᵒᵖ := op ⟨W, y.2⟩
  have h₁ :
      colimit.ι (G.stalkDiagram y.1) j ≫
          (HasColimit.isoOfNatIso (G.stalkDiagramIso basisFact.out y.1)).hom ≫
          (Functor.Final.colimitIso (basisOpenNhdsToOpenNhds B y.1).op
            ((OpenNhds.inclusion y.1).op ⋙ (G.extend basisFact.out).presheaf)).hom =
        (G.stalkDiagramIso basisFact.out y.1).hom.app j ≫
          colimit.ι (G.extendStalkDiagram basisFact.out y.1) j ≫
          (Functor.Final.colimitIso (basisOpenNhdsToOpenNhds B y.1).op
            ((OpenNhds.inclusion y.1).op ⋙ (G.extend basisFact.out).presheaf)).hom := by
    -- First normalize the comparison coming from the diagram isomorphism.
    simpa [Category.assoc] using HasColimit.isoOfNatIso_ι_hom (G.stalkDiagramIso basisFact.out y.1) j
  have h₂base := Functor.Final.ι_colimitIso_hom (basisOpenNhdsToOpenNhds B y.1).op
    ((OpenNhds.inclusion y.1).op ⋙ (G.extend basisFact.out).presheaf) j
  have h₂ :
      (G.stalkDiagramIso basisFact.out y.1).hom.app j ≫
          colimit.ι (G.extendStalkDiagram basisFact.out y.1) j ≫
          (Functor.Final.colimitIso (basisOpenNhdsToOpenNhds B y.1).op
            ((OpenNhds.inclusion y.1).op ⋙ (G.extend basisFact.out).presheaf)).hom =
        (G.stalkDiagramIso basisFact.out y.1).hom.app j ≫ (G.extend basisFact.out).presheaf.germ W.1 y.1 y.2 := by
    -- Then pass from the basis-neighborhood colimit to the ordinary germ on `W`.
    simpa [j, BasisSiteSheaf.extendStalkDiagram, Category.assoc] using
      congrArg (fun k ↦ (G.stalkDiagramIso basisFact.out y.1).hom.app j ≫ k) h₂base
  have h₃ :
      (G.stalkDiagramIso basisFact.out y.1).hom.app j ≫ (G.extend basisFact.out).presheaf.germ W.1 y.1 y.2 =
        G.restrictExtendComponentHom basisFact.out (op W) ≫ (G.extend basisFact.out).presheaf.germ W.1 y.1 y.2 := by
    -- On the chosen basis neighborhood, the diagram comparison is literally the restriction map.
    simp [j, BasisSiteSheaf.stalkDiagramIso, BasisSiteSheaf.restrictExtendComponentHom]
  exact CategoryTheory.congr_fun (h₁.trans (h₂.trans h₃)) sW
-/

/-
  letI : Functor.Final (basisOpenNhdsToOpenNhds B y.1).op :=
    basisOpenNhdsToOpenNhds_final basisFact.out y.1
  let j : (BasisOpenNhds B y.1)ᵒᵖ := op ⟨W, y.2⟩
  have h₁ :
      colimit.ι (𝒪.stalkDiagram y.1) j ≫
          (HasColimit.isoOfNatIso (𝒪.stalkDiagramIso basisFact.out y.1)).hom ≫
          (Functor.Final.colimitIso (basisOpenNhdsToOpenNhds B y.1).op
            ((OpenNhds.inclusion y.1).op ⋙ (𝒪.extend basisFact.out).presheaf)).hom =
        (𝒪.stalkDiagramIso basisFact.out y.1).hom.app j ≫
          colimit.ι (𝒪.extendStalkDiagram basisFact.out y.1) j ≫
          (Functor.Final.colimitIso (basisOpenNhdsToOpenNhds B y.1).op
            ((OpenNhds.inclusion y.1).op ⋙ (𝒪.extend basisFact.out).presheaf)).hom := by
    -- Normalize the basis-stalk comparison exactly as in the additive case.
    simpa [Category.assoc] using HasColimit.isoOfNatIso_ι_hom (𝒪.stalkDiagramIso basisFact.out y.1) j
  have h₂base := Functor.Final.ι_colimitIso_hom (basisOpenNhdsToOpenNhds B y.1).op
    ((OpenNhds.inclusion y.1).op ⋙ (𝒪.extend basisFact.out).presheaf) j
  have h₂ :
      (𝒪.stalkDiagramIso basisFact.out y.1).hom.app j ≫
          colimit.ι (𝒪.extendStalkDiagram basisFact.out y.1) j ≫
          (Functor.Final.colimitIso (basisOpenNhdsToOpenNhds B y.1).op
            ((OpenNhds.inclusion y.1).op ⋙ (𝒪.extend basisFact.out).presheaf)).hom =
        (𝒪.stalkDiagramIso basisFact.out y.1).hom.app j ≫ (𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2 := by
    -- Then pass from the basis-neighborhood colimit to the usual germ on `W`.
    simpa [j, BasisSiteSheaf.extendStalkDiagram, Category.assoc] using
      congrArg (fun k ↦ (𝒪.stalkDiagramIso basisFact.out y.1).hom.app j ≫ k) h₂base
  have h₃ :
      (𝒪.stalkDiagramIso basisFact.out y.1).hom.app j ≫ (𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2 =
        𝒪.restrictExtendComponentHom basisFact.out (op W) ≫ (𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2 := by
    -- On the chosen basis neighborhood, the diagram comparison is the restriction map.
    simp [j, BasisSiteSheaf.stalkDiagramIso, BasisSiteSheaf.restrictExtendComponentHom]
  have hcompare :
      BasisSiteSheaf.stalkComparison 𝒪 basisFact.out y.1
        (colimit.ι (𝒪.stalkDiagram y.1) j rW) =
          (𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2
            (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W) rW) := by
    exact CategoryTheory.congr_fun (h₁.trans (h₂.trans h₃)) rW
  -- Apply the inverse stalk comparison to the normalized germ equality.
  simpa [j, extendRingSectionToStalkFamily] using
    (congrArg (inv (BasisSiteSheaf.stalkComparison 𝒪 basisFact.out y.1)) hcompare).symm
-/

/-
  letI : IsFiltered ((BasisOpenNhds B y.1)ᵒᵖ) := basisOpenNhds_isFiltered (B := B) (hB := basisFact.out) y.1
  letI (i : (BasisOpenNhds B y.1)ᵒᵖ) :
      Module ((𝒪.stalkDiagram y.1).obj i)
        (((moduleAddSheaf 𝒪 ℱ).stalkDiagram y.1).obj i) := by
    change Module (𝒪.1.obj (op (unop i).obj))
      (ℱ.val.obj (op (unop i).obj))
    infer_instance
  let j : (BasisOpenNhds B y.1)ᵒᵖ := op ⟨W, y.2⟩
  -- Replace both extracted families by the corresponding colimit generators on `W`.
  calc
    BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1
        (extendRingSectionToStalkFamily 𝒪 W.1
            (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W) rW) y •
          extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) W.1
            (BasisSiteSheaf.restrictExtendComponentHom
              (moduleAddSheaf 𝒪 ℱ) basisFact.out (op W) mW) y) =
      BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1
        (colimit.ι ((moduleAddSheaf 𝒪 ℱ).stalkDiagram y.1) j (rW • mW)) := by
          rw [extendRingSectionToStalkFamily_restrictExtend_eq_colimit_ι 𝒪 W rW y]
          rw [extendSectionToStalkFamily_restrictExtend_eq_colimit_ι
            (moduleAddSheaf 𝒪 ℱ) W mW y]
          -- The filtered-colimit module structure is generated by the literal basis-open formula.
          simpa [j] using congrArg
            (BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1)
            ((Limits.IsColimit.ι_smul (𝒪.stalkDiagram y.1)
              ((moduleAddSheaf 𝒪 ℱ).stalkDiagram y.1)
              (fun {i j} f r m ↦ by
                change (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) (r • m) =
                  (ConcreteCategory.hom (𝒪.1.map f.unop.hom.op)) r •
                    (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) m
                exact ℱ.val.map_smul f.unop.hom.op r m)
              (Limits.colimit.isColimit _) (Limits.colimit.isColimit _) j rW mW).symm)
    _ = ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.germ W.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom (moduleAddSheaf 𝒪 ℱ) basisFact.out
            (op W) (rW • mW)) := by
          simpa [j] using
            stalkComparison_basisOpen_eq_germ (moduleAddSheaf 𝒪 ℱ) W y (rW • mW)
-/

/-
  intro y
  let iWV : W ⟶ V :=
    ObjectProperty.homMk (P := fun Z : Opens X ↦ Z ∈ B) (homOfLE hWV)
  have hnat :=
    CategoryTheory.congr_fun
      (BasisSiteSheaf.restrictExtendHom_naturality 𝒪 basisFact.out (i := iWV.op)) rV
  -- Naturality identifies the restricted extension section with the extension of the restricted
  -- ring section on the smaller basis open.
  calc
    BasisSiteSheaf.stalkComparison 𝒪 basisFact.out y.1 (t ⟨y.1, hVU (hWV y.2)⟩) =
        (𝒪.extend basisFact.out).presheaf.germ V.1 y.1 (hWV y.2)
          (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op V) rV) := by
          simpa using hrV ⟨y.1, hWV y.2⟩
    _ = (𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2
          ((𝒪.extend basisFact.out).presheaf.map iWV.hom.op
            (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op V) rV)) := by
          symm
          simpa [iWV] using
            (𝒪.extend basisFact.out).presheaf.germ_res_apply iWV.hom y.1 y.2
              (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op V) rV)
    _ = (𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W)
            (𝒪.presheaf.map iWV.op rV)) := by
          simpa [iWV] using congrArg
            ((𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2) hnat.symm
-/

/-
  let G : BasisSiteSheaf AddCommGrpCat B := moduleAddSheaf 𝒪 ℱ
  -- Compare the extracted basis-stalk families after restricting from `V.unop` to `U.unop`.
  apply extendSections_ext (G := G)
  funext x
  -- Restrict the left-hand section, expand both scalar products, and compare the resulting
  -- pointwise stalk families.
  calc
    extendSectionToStalkFamily G V.unop ((G.extend basisFact.out).presheaf.map i (r • m)) x =
      extendSectionToStalkFamily G U.unop (r • m) ⟨x.1, i.unop.le x.2⟩ := by
        simpa [G] using extendSectionToStalkFamily_map (G := G) i.unop (r • m) x
    _ = extendRingSectionToStalkFamily 𝒪 U.unop r ⟨x.1, i.unop.le x.2⟩ •
          extendSectionToStalkFamily G U.unop m ⟨x.1, i.unop.le x.2⟩ := by
        simpa [G] using congrFun (extendModuleSectionSMul_stalkFamily 𝒪 ℱ U.unop r m) ⟨x.1, i.unop.le x.2⟩
    _ = extendRingSectionToStalkFamily 𝒪 V.unop ((𝒪.extend basisFact.out).presheaf.map i r) x •
          extendSectionToStalkFamily G V.unop ((G.extend basisFact.out).presheaf.map i m) x := by
        rw [← extendRingSectionToStalkFamily_map (𝒪 := 𝒪) i.unop r x]
        rw [← extendSectionToStalkFamily_map (G := G) i.unop m x]
        have hi : i.unop.op = i := Quiver.Hom.unop_op i
        simpa [hi]
    _ = extendSectionToStalkFamily G V.unop
          ((((𝒪.extend basisFact.out).presheaf.map i) r) • (((G.extend basisFact.out).presheaf.map i) m)) x := by
        simpa [G] using
          (congrFun
            (extendModuleSectionSMul_stalkFamily 𝒪 ℱ V.unop
              (((𝒪.extend basisFact.out).presheaf.map i) r) (((G.extend basisFact.out).presheaf.map i) m)) x).symm
-/

/-
  let G : BasisSiteSheaf AddCommGrpCat B := moduleAddSheaf 𝒪 ℱ
  apply extendSections_ext (G := G)
  funext y
  letI : IsFiltered ((BasisOpenNhds B y.1)ᵒᵖ) := basisOpenNhds_isFiltered (B := B) (hB := basisFact.out) y.1
  letI (i : (BasisOpenNhds B y.1)ᵒᵖ) :
      Module ((𝒪.stalkDiagram y.1).obj i)
        ((G.stalkDiagram y.1).obj i) := by
    change Module (𝒪.1.obj (op (unop i).obj))
      (ℱ.val.obj (op (unop i).obj))
    infer_instance
  let j : (BasisOpenNhds B y.1)ᵒᵖ := op ⟨U.unop, y.2⟩
  -- On the basis open itself, the reconstructed scalar action is the original module action.
  calc
    extendSectionToStalkFamily G ((basisOpenInclusion B).obj U.unop)
        (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U (r • m)) y =
      colimit.ι (G.stalkDiagram y.1) j (r • m) := by
        simpa [G, j] using
          extendSectionToStalkFamily_restrictExtend_eq_colimit_ι (G := G) U.unop (r • m) y
    _ = colimit.ι (𝒪.stalkDiagram y.1) j r • colimit.ι (G.stalkDiagram y.1) j m := by
      simpa [G, j] using
        Limits.IsColimit.ι_smul (𝒪.stalkDiagram y.1)
          (G.stalkDiagram y.1)
          (fun {i j} f r' m' ↦ by
            change (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) (r' • m') =
              (ConcreteCategory.hom (𝒪.1.map f.unop.hom.op)) r' •
                (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) m'
            exact ℱ.val.map_smul f.unop.hom.op r' m')
          (Limits.colimit.isColimit _) (Limits.colimit.isColimit _) j r m
    _ = extendRingSectionToStalkFamily 𝒪 ((basisOpenInclusion B).obj U.unop)
          (𝒪.restrictExtendComponentHom basisFact.out U r) y •
        extendSectionToStalkFamily G ((basisOpenInclusion B).obj U.unop)
          (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U m) y := by
        have hr :
            colimit.ι (𝒪.stalkDiagram y.1) j r =
              extendRingSectionToStalkFamily 𝒪 ((basisOpenInclusion B).obj U.unop)
                (𝒪.restrictExtendComponentHom basisFact.out U r) y := by
          simpa [j] using
            (extendRingSectionToStalkFamily_restrictExtend_eq_colimit_ι
              (𝒪 := 𝒪) U.unop r y).symm
        have hm :
            colimit.ι (G.stalkDiagram y.1) j m =
              extendSectionToStalkFamily G ((basisOpenInclusion B).obj U.unop)
                (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U m) y := by
          simpa [G, j] using
            (extendSectionToStalkFamily_restrictExtend_eq_colimit_ι
              (G := G) U.unop m y).symm
        rw [hr, hm]
    _ = extendSectionToStalkFamily G ((basisOpenInclusion B).obj U.unop)
          (𝒪.restrictExtendComponentHom basisFact.out U r •
            BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U m) y := by
        simpa [G] using
          (congrFun
            (extendModuleSectionSMul_stalkFamily 𝒪 ℱ ((basisOpenInclusion B).obj U.unop)
              (𝒪.restrictExtendComponentHom basisFact.out U r)
              (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out U m)) y).symm
-/

end BasisSiteSheaf

end

namespace BasisSiteSheaf

variable {X : TopCat.{u}} {B : Set (Opens X)}

end BasisSiteSheaf
