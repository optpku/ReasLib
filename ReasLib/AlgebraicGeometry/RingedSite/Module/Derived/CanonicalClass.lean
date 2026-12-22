/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor

/-!
# Canonical class of a bounded-above complex on a square-zero ringed site

Along a locally surjective square-zero map `π : 𝒪 ⟶ 𝒪₀` of ring sheaves with kernel ideal `ℐ`,
every `K₀` in `D⁻(𝒪₀)` has a canonical morphism `ω(K₀) : K₀ ⟶ (K₀ ⊗ᴸ ℐ[0])⟦2⟧` in `D(𝒪₀)`.
A bounded-above representative is lifted
to a successive family of flat `𝒪`-modules assembled as coproducts of `j_! 𝒪_U` on local
sections, the failure `d ∘ d` is factored through `ℐ`, and the resulting chain map of the
extended complex is transported along the quasi-isomorphism and the K-flat identification.
-/

public section

open CategoryTheory
open CategoryTheory.Limits
open ZeroObject
open CategoryTheory.MonoidalCategory
open ComplexShape
open DerivedCategory
open HomologicalComplex
open Opposite
open SheafOfModules
open SheafOfModules.RingedSite
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

-- Local instance justification (defeq pin): RingedSiteDerived fixes the standard derived category, while Q, singleFunctor, and the derived-tensor interfaces have a free HasDerivedCategory parameter; this registration selects that same standard presentation.

/-- Degree identity `n + 1 + 1 = n + 2`. -/
private def int_succ_succ (n : ℤ) : n + 1 + 1 = n + 2 :=
  (add_assoc n 1 1).trans (congrArg (HAdd.hAdd n) one_add_one_eq_two)

/-- Offset conversion `a + 1 - (k + 1) = (a + 1 - k) - 1`. -/
private def int_offset_succ (a : ℤ) (k : ℕ) : a + 1 - (k + 1 : ℕ) = (a + 1 - k) - 1 :=
  (congrArg (fun z : ℤ ↦ a + 1 - z) (Nat.cast_succ k)).trans
    (sub_add_eq_sub_sub (a + 1) (k : ℤ) 1)

/-- Recovering a cohomological degree from its `ℕ`-offset below `a + 1`. -/
private def int_offset_to_degree (a n : ℤ) (hn : n ≤ a + 1) :
    a + 1 - (a + 1 - n).toNat = n :=
  (congrArg (fun z : ℤ ↦ a + 1 - z) (Int.toNat_of_nonneg (sub_nonneg.mpr hn))).trans
    (sub_sub_cancel (a + 1) n)

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable {𝒪 𝒪₀ : Sheaf J CommRingCat.{w}}
variable (π : 𝒪 ⟶ 𝒪₀)
variable [Sheaf.IsLocallySurjective π]
variable [(restrictionAlong π).IsRightAdjoint]
variable (h_sq : KernelIdeal.IsSquareZero π)
variable [SheafOfModules.Localization.HasLowerShriek.{w} (ringSheaf J 𝒪)]

section

omit [(restrictionAlong π).IsRightAdjoint]
  [SheafOfModules.Localization.HasLowerShriek.{w} (ringSheaf J 𝒪)]
  

end

/-- Pairs `(U, s)` of a site object in universe `w` and a local section of an `𝒪`-module. -/
private def localSectionIndex
    (M : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :=
  Σ U : C, (M.val.obj (op U) : Type w)

/-- Coproduct of `j_! 𝒪_U` indexed by all local sections of `M`. -/
private noncomputable def sectionCoproduct
    (M : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  @sigmaObj (localSectionIndex M) (ringedSiteModuleCategory.{u, v, w, w} J 𝒪)
    inferInstance (fun i : localSectionIndex M ↦ SheafOfModules.Localization.structureModule (ringSheaf J 𝒪) i.1)
    (by
      refine @HasColimitsOfShape.has_colimit _ _ _ _
        (@HasColimitsOfShape.of_small.{w, w} _ _ inferInstance
          (Discrete (localSectionIndex M)) _ ?_ inferInstance)
        (Discrete.functor (fun i : localSectionIndex M ↦ SheafOfModules.Localization.structureModule (ringSheaf J 𝒪) i.1))
      exact @small_map _ _
        (@small_sigma C (fun U : C ↦ (M.val.obj (op U) : Type w))
          (@Small.trans_univLE.{max u v, w, u} C (small_max.{v} C) inferInstance)
          (fun _ ↦ inferInstance)) discreteEquiv)

/-- The summand map `j_{U!} 𝒪_U ⟶ M` sending the universal section to `s`. -/
private noncomputable def structureSummandHom
    (M : ringedSiteModuleCategory.{u, v, w, w} J 𝒪)
    (i : localSectionIndex M) :
    SheafOfModules.Localization.structureModule (ringSheaf J 𝒪) i.1 ⟶ M :=
  (SheafOfModules.Localization.structureModuleHomEquiv (ringSheaf J 𝒪) i.1 M).symm i.2

/-- Evaluation of the local-section coproduct on `M`. -/
private noncomputable def sectionCoproductHom
    (M : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    sectionCoproduct M ⟶ M :=
  @Sigma.desc (localSectionIndex M) (ringedSiteModuleCategory.{u, v, w, w} J 𝒪)
    inferInstance (fun i : localSectionIndex M ↦ SheafOfModules.Localization.structureModule (ringSheaf J 𝒪) i.1)
    (by
      refine @HasColimitsOfShape.has_colimit _ _ _ _
        (@HasColimitsOfShape.of_small.{w, w} _ _ inferInstance
          (Discrete (localSectionIndex M)) _ ?_ inferInstance)
        (Discrete.functor (fun i : localSectionIndex M ↦ SheafOfModules.Localization.structureModule (ringSheaf J 𝒪) i.1))
      exact @small_map _ _
        (@small_sigma C (fun U : C ↦ (M.val.obj (op U) : Type w))
          (@Small.trans_univLE.{max u v, w, u} C (small_max.{v} C) inferInstance)
          (fun _ ↦ inferInstance)) discreteEquiv) M (structureSummandHom M)

/-- The adjunction unit of extension/restriction along `π`. -/
private noncomputable abbrev extendRestrictUnit
    (M : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    M ⟶ (restrictionAlong π).obj
      ((ChangeOfRings.extendScalars (ringSheafMap π)).obj M) :=
  (ChangeOfRings.extendRestrictAdjunction (ringSheafMap π)).unit.app M

/-- Restriction of a successive differential of `K` to an `𝒪`-module morphism. -/
private noncomputable def restrictedDiff
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ) :
    (restrictionAlong π).obj (K.X (e - 1)) ⟶ (restrictionAlong π).obj (K.X e) :=
  (restrictionAlong π).map
    (K.d (e - 1) (e - 1 + 1) ≫ eqToHom (congrArg K.X (sub_add_cancel e 1)))

/-- Cycles in a lifted term that map to boundaries in `K`, as an `𝒪`-module pullback. -/
private noncomputable def cycleBoundaryPullback
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ)
    {F Fprev : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (dOut : F ⟶ Fprev)
    (toK : F ⟶ (restrictionAlong π).obj (K.X e)) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  pullback (kernel.ι (dOut ≫ extendRestrictUnit π Fprev) ≫ toK) (restrictedDiff π K e)

/-- Kernel of `π_* (K^{e - 1} ⟶ K^e)`, whose local sections give a cycle-covering summand. -/
private noncomputable def homologyKernelRestrict
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  kernel (restrictedDiff π K e)

/-- The B-summand of the next lifted term is the local-section coproduct of the cycle pullback. -/
private noncomputable def liftSummandB
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ)
    {F Fprev : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (dOut : F ⟶ Fprev)
    (toK : F ⟶ (restrictionAlong π).obj (K.X e)) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  sectionCoproduct (cycleBoundaryPullback π K e dOut toK)

/-- The C-summand of the next lifted term is the local-section coproduct of homology cycles. -/
private noncomputable def liftSummandC
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  sectionCoproduct (homologyKernelRestrict π K e)

/-- The B-summand map into the previous lifted term. -/
private noncomputable def liftSummandBToPrev
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ)
    {F Fprev : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (dOut : F ⟶ Fprev)
    (toK : F ⟶ (restrictionAlong π).obj (K.X e)) :
    liftSummandB π K e dOut toK ⟶ F :=
  sectionCoproductHom (cycleBoundaryPullback π K e dOut toK) ≫
    pullback.fst (kernel.ι (dOut ≫ extendRestrictUnit π Fprev) ≫ toK)
      (restrictedDiff π K e) ≫
    kernel.ι (dOut ≫ extendRestrictUnit π Fprev)

/-- The B-summand comparison into `π_* K^{e - 1}`. -/
private noncomputable def liftSummandBToK
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ)
    {F Fprev : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (dOut : F ⟶ Fprev)
    (toK : F ⟶ (restrictionAlong π).obj (K.X e)) :
    liftSummandB π K e dOut toK ⟶ (restrictionAlong π).obj (K.X (e - 1)) :=
  sectionCoproductHom (cycleBoundaryPullback π K e dOut toK) ≫
    pullback.snd (kernel.ι (dOut ≫ extendRestrictUnit π Fprev) ≫ toK)
      (restrictedDiff π K e)

/-- The C-summand comparison into `π_* K^{e - 1}`. -/
private noncomputable def liftSummandCToK
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ) :
    liftSummandC π K e ⟶ (restrictionAlong π).obj (K.X (e - 1)) :=
  sectionCoproductHom (homologyKernelRestrict π K e) ≫ kernel.ι (restrictedDiff π K e)

/-- The direct sum `B ⊞ C` of the boundary-killing and cycle-covering modules. -/
private noncomputable def liftSuccX
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ)
    {F Fprev : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (dOut : F ⟶ Fprev)
    (toK : F ⟶ (restrictionAlong π).obj (K.X e)) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  liftSummandB π K e dOut toK ⊞ liftSummandC π K e

/-- Outgoing differential of the successor term onto the previous lifted module. -/
private noncomputable def liftSuccDOut
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ)
    {F Fprev : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (dOut : F ⟶ Fprev)
    (toK : F ⟶ (restrictionAlong π).obj (K.X e)) :
    liftSuccX π K e dOut toK ⟶ F :=
  biprod.desc (liftSummandBToPrev π K e dOut toK) 0

/-- Comparison of the successor term into `π_* K^{e - 1}`. -/
private noncomputable def liftSuccToK
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (e : ℤ)
    {F Fprev : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (dOut : F ⟶ Fprev)
    (toK : F ⟶ (restrictionAlong π).obj (K.X e)) :
    liftSuccX π K e dOut toK ⟶ (restrictionAlong π).obj (K.X (e - 1)) :=
  biprod.desc (liftSummandBToK π K e dOut toK) (liftSummandCToK π K e)

/-- One degree of the recursive flat lift: a flat `𝒪`-module assembled from `j_! 𝒪_U`, its comparison
to `K`, and the outgoing differential onto the previous stage. -/
private def FlatLiftStage
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a : ℤ) (k : ℕ) :=
  Σ F : ringedSiteModuleCategory.{u, v, w, w} J 𝒪,
    Σ Fpred : ringedSiteModuleCategory.{u, v, w, w} J 𝒪,
      (F ⟶ (restrictionAlong π).obj (K.X (a + 1 - k))) × (F ⟶ Fpred)

namespace FlatLiftStage

/-- The `𝒪`-module `F^{a + 1 - k}` of a recursive lift stage. -/
private def F
    {K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ}
    {a : ℤ} {k : ℕ} (s : FlatLiftStage π K a k) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  s.1

/-- The previous module of a recursive lift stage. -/
private def Fpred
    {K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ}
    {a : ℤ} {k : ℕ} (s : FlatLiftStage π K a k) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  s.2.1

/-- The comparison `F^{a + 1 - k} ⟶ π_* K^{a + 1 - k}` of a recursive lift stage. -/
private def toK
    {K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ}
    {a : ℤ} {k : ℕ} (s : FlatLiftStage π K a k) :
    F π s ⟶ (restrictionAlong π).obj (K.X (a + 1 - k)) :=
  s.2.2.1

/-- The outgoing differential from a recursive lift stage to its previous module. -/
private def dOut
    {K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ}
    {a : ℤ} {k : ℕ} (s : FlatLiftStage π K a k) :
    F π s ⟶ Fpred π s :=
  s.2.2.2

/-- The vanishing stage in degrees `> a`. -/
private def zero
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a : ℤ) : FlatLiftStage π K a 0 :=
  ⟨0, 0, 0, 0⟩

/-- One inductive step of the recursive flat lift, taking `F^{e - 1} = B ⊞ C`. -/
private def succ
    {K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ}
    {a : ℤ} {k : ℕ} (prev : FlatLiftStage π K a k) :
    FlatLiftStage π K a (k + 1) :=
  ⟨liftSuccX π K (a + 1 - k) (dOut π prev) (toK π prev),
    F π prev,
    liftSuccToK π K (a + 1 - k) (dOut π prev) (toK π prev) ≫
      eqToHom (congrArg ((restrictionAlong π).obj ∘ K.X) (int_offset_succ a k).symm),
    liftSuccDOut π K (a + 1 - k) (dOut π prev) (toK π prev)⟩

end FlatLiftStage

/-- Termwise recursive flat lift data in offset `k` below the bound. -/
private noncomputable def flatLiftStage
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a : ℤ) (k : ℕ) : FlatLiftStage π K a k :=
  Nat.rec (motive := fun n ↦ FlatLiftStage π K a n)
    (FlatLiftStage.zero π K a) (fun _ prev ↦ FlatLiftStage.succ π prev) k

/-- The recursive successive flat lift of a bounded-above complex, as `𝒪`-modules `F^{a + 1 - k}`. -/
private noncomputable def flatLiftX
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a : ℤ) (k : ℕ) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  FlatLiftStage.F π (flatLiftStage π K a k)

/-- Comparison maps `F^{a + 1 - k} ⟶ π_* K^{a + 1 - k}` of the recursive flat lift. -/
private noncomputable def flatLiftToK
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a : ℤ) (k : ℕ) :
    flatLiftX π K a k ⟶ (restrictionAlong π).obj (K.X (a + 1 - k)) :=
  FlatLiftStage.toK π (flatLiftStage π K a k)

/-- Outgoing differentials of the recursive flat lift, targeting the previous stage. -/
private noncomputable def flatLiftDOut
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a : ℤ) (k : ℕ) :
    flatLiftX π K a k ⟶ FlatLiftStage.Fpred π (flatLiftStage π K a k) :=
  FlatLiftStage.dOut π (flatLiftStage π K a k)

/-- The `ℕ`-offset of cohomological degree `n` relative to the bound `a`. -/
private def flatLiftOffset (a n : ℤ) : ℕ :=
  Int.toNat (a + 1 - n)

/-- Term of the recursive flat lift in cohomological degree `n`. -/
private noncomputable def flatLiftTerm
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a n : ℤ) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  flatLiftX π K a (flatLiftOffset a n)

/-- Commuting `a + 1 - (n + 1)` into the `1 + a - (1 + n)` association. -/
private def int_add_one_sub_add_one (a n : ℤ) : a + 1 - (n + 1) = 1 + a - (1 + n) :=
  (congrArg (fun z : ℤ ↦ z - (n + 1)) (add_comm a 1)).trans
    (congrArg (fun z : ℤ ↦ 1 + a - z) (add_comm n 1))

/-- The offset of degree `n + 1` is the predecessor of the offset of degree `n` when `n ≤ a`. -/
private def flatLiftOffset_succ (a n : ℤ) (hn : n ≤ a) :
    (flatLiftOffset a n).pred = flatLiftOffset a (n + 1) :=
  Nat.cast_injective (R := ℤ) <|
    (congrArg (fun m : ℕ ↦ (m : ℤ))
        (Nat.pred_eq_sub_one (n := (a + 1 - n).toNat))).trans <|
      (Int.toNat_pred_coe_of_pos (sub_pos.mpr (Int.lt_add_one_iff.mpr hn))).trans <|
        (sub_sub (a + 1) n 1).trans <|
          (int_add_one_sub_add_one a n).trans <|
            (Int.toNat_of_nonneg
                (sub_nonneg.mpr (add_le_add_right hn (1 : ℤ)))).symm.trans <|
              congrArg (fun z : ℤ ↦ (z.toNat : ℤ)) (int_add_one_sub_add_one a n).symm

/-- Unfolding of the successor stage of the recursive flat lift. -/
private def flatLiftStage_succ_eq
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a : ℤ) (k : ℕ) :
    flatLiftStage π K a (k + 1) = FlatLiftStage.succ π (flatLiftStage π K a k) :=
  Nat.rec_add_one (C := fun n ↦ FlatLiftStage π K a n)
    (FlatLiftStage.zero π K a) (fun _ prev ↦ FlatLiftStage.succ π prev) k

/-- The previous-stage field at a positive offset is the lifted term in the next cohomological degree. -/
private def flatLift_Fpred_term
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a n : ℤ) (hn : n ≤ a) :
    FlatLiftStage.Fpred π (flatLiftStage π K a (flatLiftOffset a n)) =
      flatLiftTerm π K a (n + 1) :=
  match hoff : flatLiftOffset a n with
  | 0 =>
    (not_le.mpr (Int.lt_add_one_iff.mpr hn)
      (sub_nonpos.mp (Int.toNat_eq_zero.mp hoff))).elim
  | k + 1 =>
    (congrArg (fun s : FlatLiftStage π K a (k + 1) ↦ FlatLiftStage.Fpred π s)
        (flatLiftStage_succ_eq π K a k)).trans <|
      (rfl : FlatLiftStage.Fpred π (FlatLiftStage.succ π (flatLiftStage π K a k)) =
          FlatLiftStage.F π (flatLiftStage π K a k)).trans
        (congrArg (flatLiftX π K a)
          ((Eq.symm (Nat.pred_succ k)).trans
            ((congrArg Nat.pred hoff).symm.trans (flatLiftOffset_succ a n hn))))

/-- `𝒪`-linear differential of the recursive flat lift in degree `n`. -/
private noncomputable def flatLiftD
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a n : ℤ) :
    flatLiftTerm π K a n ⟶ flatLiftTerm π K a (n + 1) :=
  if hn : n ≤ a then
    flatLiftDOut π K a (flatLiftOffset a n) ≫
      eqToHom (flatLift_Fpred_term π K a n hn)
  else
    0

/-- Scalar extension of a term of the recursive flat lift. -/
private noncomputable def extendLiftTerm
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a n : ℤ) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀ :=
  (ChangeOfRings.extendScalars (ringSheafMap π)).obj (flatLiftTerm π K a n)

/-- Scalar extension of a differential of the recursive flat lift. -/
private noncomputable def extendLiftD
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a i j : ℤ) :
    extendLiftTerm π K a i ⟶ extendLiftTerm π K a j :=
  if hij : i + 1 = j then
    (ChangeOfRings.extendScalars (ringSheafMap π)).map (flatLiftD π K a i) ≫
      eqToHom (congrArg (extendLiftTerm π K a) hij)
  else
    0

/-- Adjunct of the stage comparison, as an `𝒪₀`-linear map `F₀^n ⟶ K^n`. -/
private noncomputable def extendLiftToK
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J 𝒪₀) ℤ)
    (a n : ℤ) :
    extendLiftTerm π K a n ⟶ K.X n :=
  if hn : n ≤ a + 1 then
    (ChangeOfRings.extendRestrictHomEquiv (ringSheafMap π)
        (flatLiftTerm π K a n) (K.X n)).symm
      (flatLiftToK π K a (flatLiftOffset a n) ≫
        eqToHom (congrArg ((restrictionAlong π).obj ∘ K.X)
          (int_offset_to_degree a n hn)))
  else
    0

end

end RingedSite.Hom.ModuleDerived
