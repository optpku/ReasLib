/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Localization
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Basis.Presentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module presentations from a quasi-compact basis

Localized structure modules attached to basis objects are treated as the values of the functor
`Localization.structureModuleFunctor`.  Finite presentations, filtered generation, and closure
properties are then expressed through reusable `ObjectProperty` APIs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace SheafOfModules.Localization.Basis

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (R : Sheaf J RingCat.{w}) (B : Set C)
variable [∀ U : C, (restriction R U : SheafOfModules.{w} R ⥤
  SheafOfModules.{w} (R.over U)).IsRightAdjoint]

/-- Lemma 18.30.6 (093B) (2), sieve-saturated specialization: enough objects in `B` give an
epimorphism from a coproduct of localized structure modules to every module sheaf. -/
@[stacks 093B "(2), sieve-saturated specialization"]
theorem exists_epi_from_coproduct
    [HasCoproducts.{max u v w} (SheafOfModules.{w} R)]
    (h_enough : J.HasEnoughObjectsWithProperty (fun U ↦ U ∈ B))
    (M : SheafOfModules.{w} R) :
    ∃ (I : Type (max u v w)) (U : I → C),
      (∀ i, U i ∈ B) ∧
        ∃ f : (∐ fun i ↦ structureModule R (U i)) ⟶ M, Epi f := by
  classical
  have homEquiv_comp (V : C) {X Y : SheafOfModules.{w} R}
      (a : structureModule R V ⟶ X) (b : X ⟶ Y) :
      structureModuleHomEquiv R V Y (a ≫ b) =
        b.val.app (op V) (structureModuleHomEquiv R V X a) := by
    dsimp only [structureModuleHomEquiv, Equiv.trans_apply]
    rw [Adjunction.homEquiv_naturality_right]
    rfl
  let I : Type (max u v w) :=
    Σ V : {V : C // V ∈ B}, ULift.{max u v} (M.val.obj (op V.1))
  let U : I → C := fun i ↦ i.1.1
  let p : ∀ i, structureModule R (U i) ⟶ M :=
    fun i ↦ (structureModuleHomEquiv R (U i) M).symm i.2.down
  refine ⟨I, U, fun i ↦ i.1.2, Sigma.desc p, ?_⟩
  constructor
  intro N g h hgh
  have hB (V : C) (hV : V ∈ B) (m : M.val.obj (op V)) :
      g.val.app (op V) m = h.val.app (op V) m := by
    let i : I := ⟨⟨V, hV⟩, ⟨m⟩⟩
    have hp : p i ≫ g = p i ≫ h := by
      simpa only [Sigma.ι_comp_desc_assoc] using
        congrArg (fun k ↦ Sigma.ι (fun i ↦ structureModule R (U i)) i ≫ k) hgh
    have hn := congrArg (structureModuleHomEquiv R V N) hp
    simpa only [homEquiv_comp, p, U, i, Equiv.apply_symm_apply] using hn
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro X
  ext x
  obtain ⟨S, hS, hSB⟩ := h_enough X.unop
  apply N.isSheaf.isSeparated X.unop (Sieve.generate S) hS
  rintro V f ⟨W, a, b, hb, rfl⟩
  change N.val.map ((a ≫ b).op) (g.val.app X x) =
    N.val.map ((a ≫ b).op) (h.val.app X x)
  rw [op_comp, PresheafOfModules.map_comp_apply, PresheafOfModules.map_comp_apply,
    ← PresheafOfModules.naturality_apply g.val b.op,
    ← PresheafOfModules.naturality_apply h.val b.op]
  exact congrArg (fun m : N.val.obj (op W) ↦ N.val.map a.op m)
    (hB W (hSB b hb) (M.val.map b.op x))

end SheafOfModules.Localization.Basis

namespace SheafOfModules.Localization.Basis

variable {C : Type u} [Category.{v} C] {K : Coverage C}
variable [HasWeakSheafify K.toGrothendieck AddCommGrpCat.{w}]
variable [K.toGrothendieck.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (R : Sheaf K.toGrothendieck RingCat.{w}) (B : Set C)
variable [∀ U : C, (restriction R U : SheafOfModules.{w} R ⥤
  SheafOfModules.{w} (R.over U)).IsRightAdjoint]

/-- Lemma 18.30.6 (093B) (2): enough objects for a chosen coverage give an epimorphism from a
coproduct of localized structure modules to every module sheaf. -/
@[stacks 093B "(2)"]
theorem existsEpiFromCoproduct
    [HasCoproducts.{max u v w} (SheafOfModules.{w} R)]
    (hEnough : K.HasEnoughObjectsWithProperty (fun U ↦ U ∈ B))
    (M : SheafOfModules.{w} R) :
    ∃ (I : Type (max u v w)) (U : I → C),
      (∀ i, U i ∈ B) ∧
        ∃ f : (∐ fun i ↦ structureModule R (U i)) ⟶ M, Epi f := by
  apply exists_epi_from_coproduct R B ?_ M
  intro U
  obtain ⟨S, hS, hSB⟩ := hEnough U
  exact ⟨S, CategoryTheory.Coverage.Saturate.of U S hS, hSB⟩

end SheafOfModules.Localization.Basis
