/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Pullback

/-!
# A non-killable H¹ class on the projective line

The ideal sheaf of `{0, ∞} ⊂ ℙ¹_k` is invertible, and the connecting class of the
indicator section of `i_* 𝒪_Z` at `0` remains nonzero after pullback along every
finite surjective scheme morphism.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory CategoryTheory.Limits
open Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLine.NonkillableClass

variable (k : Type u) [Field k]

/-- The homogeneous zero locus `V(y)` on `ℙ¹_k`, whose unique closed point is `0 = [1 : 0]`. -/
def zeroLocus : Closeds (scheme k) :=
  ⟨ProjectiveSpectrum.zeroLocus (grading k) {y k},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

/-- The homogeneous zero locus `V(x)` on `ℙ¹_k`, whose unique closed point is `∞ = [0 : 1]`. -/
def infinityLocus : Closeds (scheme k) :=
  ⟨ProjectiveSpectrum.zeroLocus (grading k) {x k},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

/-- The reduced closed subscheme `Z = {0, ∞}` of `ℙ¹_k`, as the scheme-theoretic union of `V(y)`
and `V(x)`. In the ideal-sheaf lattice this is the infimum, equivalently
`vanishingIdeal (zeroLocus k ⊔ infinityLocus k)`. -/
def twoPointDivisor : (scheme k).IdealSheafData :=
  vanishingIdeal (zeroLocus k) ⊓ vanishingIdeal (infinityLocus k)

/-- `twoPointDivisor k` is the vanishing ideal of the closed set `{0, ∞}`. -/
theorem twoPointDivisor_eq :
    twoPointDivisor k = vanishingIdeal (zeroLocus k ⊔ infinityLocus k) := by
  simp [twoPointDivisor]

/-- The affine zero section is evaluation at zero in polynomial coordinates. -/
private theorem affineLineZero_comp_specIso :
    affineLineZero k ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : ULift.{u} (Fin 1) ↦ 0))) := by
  apply (cancel_mono (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply AffineSpace.hom_ext
  · simp only [affineLineZero, AffineSpace.homOfVector_over,
      Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    symm
    rw [Spec.map_eq_id]
    ext r : 2
    simp
  · intro j
    rw [affineLineZero, AffineSpace.homOfVector_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    change 0 = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
      ((MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : ULift.{u} (Fin 1) ↦ 0)) (MvPolynomial.X j))
    simp only [MvPolynomial.eval₂Hom_X', map_zero]

/-- The other homogeneous coordinate vanishes at the zero of either standard chart. -/
private theorem zeroOnChart_coordinate_mem (i : Fin 2) :
    coordinate k (i.succAbove 0) ∈
      (((affineLineZero k ≫ (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv) ≫
          (ProjectiveSpace.coordinateBasicOpen (R := k) 1 i).1.ι).base
        (IsLocalRing.closedPoint k)).asHomogeneousIdeal := by
  let q : (ProjectiveSpace.coordinateBasicOpen (R := k) 1 i).1.toScheme :=
    (affineLineZero k ≫ (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv).base
      (IsLocalRing.closedPoint k)
  let t : HomogeneousLocalization.NumDenSameDeg (grading k)
      (Submonoid.powers (coordinate k i)) :=
    ⟨1, ⟨coordinate k (i.succAbove 0), MvPolynomial.isHomogeneous_X k (i.succAbove 0)⟩,
      ⟨coordinate k i, MvPolynomial.isHomogeneous_X k i⟩, ⟨1, by simp⟩⟩
  have hmap : affineLineZero k ≫ (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv ≫
      (Proj.basicOpenIsoSpec (grading k) (coordinate k i)
        (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one).hom =
      Spec.map (CommRingCat.ofHom ((MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ 0)).comp
        (ProjectiveSpace.CoordinateChart.dehomogenization (R := k) 1 i Equiv.ulift.symm))) := by
    simp only [ProjectiveSpace.CoordinateChart.iso,
      ProjectiveSpace.CoordinateChart.isoWith, Iso.trans_inv, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [← Category.assoc, affineLineZero_comp_specIso k]
    simp only [Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op]
    erw [← Spec.map_comp]
    rfl
  apply (ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (grading k) q t).mp
  change HomogeneousLocalization.mk t ∈
    ((affineLineZero k ≫ (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv ≫
      (Proj.basicOpenIsoSpec (grading k) (coordinate k i)
        (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one).hom).base
      (IsLocalRing.closedPoint k)).asIdeal
  rw [hmap]
  change ((MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : ULift.{u} (Fin 1) ↦ 0))
    (ProjectiveSpace.CoordinateChart.dehomogenization (R := k) 1 i Equiv.ulift.symm
      (HomogeneousLocalization.mk t))) ∈ (IsLocalRing.closedPoint k).asIdeal
  have hratio : HomogeneousLocalization.mk t =
      ProjectiveSpace.affineChartHom (R := k) 1 i Equiv.ulift.symm (MvPolynomial.X (ULift.up 0)) := by
    simp only [ProjectiveSpace.affineChartHom_X]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (coordinate k i))
    simp [t, ProjectiveSpace.coordinateRatio, HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
  rw [hratio]
  have hd := RingHom.congr_fun
    (ProjectiveSpace.CoordinateChart.dehomogenization_comp_affineChartHom
      (R := k) 1 i Equiv.ulift.symm) (MvPolynomial.X (ULift.up 0))
  change ProjectiveSpace.CoordinateChart.dehomogenization (R := k) 1 i Equiv.ulift.symm
    (ProjectiveSpace.affineChartHom (R := k) 1 i Equiv.ulift.symm
      (MvPolynomial.X (ULift.up 0))) = MvPolynomial.X (ULift.up 0) at hd
  rw [hd]
  simp

/-- The support of `twoPointDivisor k` contains the two distinct closed points `0` and `∞`. -/
theorem twoPointDivisor_spec :
    zeroPoint k ∈ (twoPointDivisor k).support ∧
      infinityPoint k ∈ (twoPointDivisor k).support := by
  have hz : zeroPoint k ∈ zeroLocus k := by
    change {y k} ⊆ ((zeroPoint k).asHomogeneousIdeal : Set (MvPolynomial (Fin 2) k))
    simpa [Set.singleton_subset_iff, zeroPoint, zeroSection, Category.assoc] using
      zeroOnChart_coordinate_mem k 0
  have hi : infinityPoint k ∈ infinityLocus k := by
    change {x k} ⊆ ((infinityPoint k).asHomogeneousIdeal : Set (MvPolynomial (Fin 2) k))
    simpa [Set.singleton_subset_iff, infinityPoint, infinitySection, Category.assoc] using
      zeroOnChart_coordinate_mem k 1
  rw [twoPointDivisor_eq]
  change zeroPoint k ∈ ((vanishingIdeal (zeroLocus k ⊔ infinityLocus k)).support : Set (scheme k)) ∧
    infinityPoint k ∈ ((vanishingIdeal (zeroLocus k ⊔ infinityLocus k)).support : Set (scheme k))
  rw [coe_support_vanishingIdeal]
  exact ⟨Or.inl hz, Or.inr hi⟩

/-- The invertible sheaf `L = I_Z` associated to the ideal sheaf of `{0, ∞}`. -/
@[reducible]
def lineBundle : (scheme k).Modules :=
  (twoPointDivisor k).toModule

/-- `lineBundle k` is the module sheaf of the ideal of `{0, ∞}`. -/
theorem lineBundle_def : lineBundle k = (twoPointDivisor k).toModule := by
  rfl

/-- The standard affine charts `D₊(x)` and `D₊(y)` of `ℙ¹_k`. -/
private abbrev twoPointChart : Fin 2 → (scheme k).Opens :=
  fun i ↦ ProjectiveSpace.coordinateBasicOpen (R := k) 1 i

/-- The inclusions of the standard charts into the top open of `ℙ¹_k`. -/
private abbrev twoPointChartι (i : Fin 2) : twoPointChart k i ⟶ (⊤ : (scheme k).Opens) :=
  homOfLE le_top

/-- The two standard charts cover `ℙ¹_k` in the Zariski topology. -/
private theorem twoPointChart_cover_mem :
    Sieve.ofArrows (twoPointChart k) (twoPointChartι k) ∈
      Opens.grothendieckTopology (scheme k) (⊤ : (scheme k).Opens) := by
  intro z hz
  have hz' : z ∈ chartX k ⊔ chartY k := by
    rw [charts_cover]
    exact hz
  rcases hz' with hzX | hzY
  · exact ⟨twoPointChart k 0, twoPointChartι k 0,
      Sieve.ofArrows_mk _ _ (0 : Fin 2), hzX⟩
  · exact ⟨twoPointChart k 1, twoPointChartι k 1,
      Sieve.ofArrows_mk _ _ (1 : Fin 2), hzY⟩

/-- The additive sheaf `i_* 𝒪_Z` on `ℙ¹_k`. -/
private abbrev twoPointSheaf :=
  (SheafOfModules.toSheaf (scheme k).ringCatSheaf).obj
    (closedSubschemeStructureSheafOn (twoPointDivisor k))

/-- The quotient sheaf has a unique section on an open contained in both standard charts. -/
private theorem twoPointSheaf_subsingleton {W : (scheme k).Opens}
    (hWX : W ≤ chartX k) (hWY : W ≤ chartY k) :
    Subsingleton ((twoPointSheaf k).obj.obj (op W)) := by
  change Subsingleton Γ((twoPointDivisor k).subscheme, (twoPointDivisor k).subschemeι ⁻¹ᵁ W)
  have hs : ((twoPointDivisor k).support : Set (scheme k)) =
      ((zeroLocus k ⊔ infinityLocus k) : Set (scheme k)) := by
    rw [twoPointDivisor_eq, coe_support_vanishingIdeal]
    rfl
  have hW : (twoPointDivisor k).subschemeι ⁻¹ᵁ W = ⊥ := by
    apply bot_unique
    intro z hz
    have hsupport : (twoPointDivisor k).subschemeι z ∈
        ((twoPointDivisor k).support : Set (scheme k)) := by
      rw [← range_subschemeι]
      exact ⟨z, rfl⟩
    rw [hs] at hsupport
    rcases hsupport with hzero | hinfty
    · have hy : y k ∉ ((twoPointDivisor k).subschemeι z).asHomogeneousIdeal := hWY hz
      exact hy (hzero (Set.mem_singleton _))
    · have hx : x k ∉ ((twoPointDivisor k).subschemeι z).asHomogeneousIdeal := hWX hz
      exact hx (hinfty (Set.mem_singleton _))
  rw [hW]
  infer_instance

/-- The unit section of `i_* 𝒪_{V(y)}`. -/
def unitOnZero :
    Hom.globalSectionsMod (toSpec k)
      (closedSubschemeStructureSheafOn (vanishingIdeal (zeroLocus k))) :=
  (SheafOfModules.pushforwardSections
      (vanishingIdeal (zeroLocus k)).subschemeι.toRingCatSheafHom
      (RingedSpace.unitSectionFromTop
        (vanishingIdeal (zeroLocus k)).subscheme.toRingedSpace
        (RingedSpace.unitTopValue
          (vanishingIdeal (zeroLocus k)).subscheme.toRingedSpace))).1 (op ⊤)

/-- The local section of `i_* 𝒪_Z` that is `1` on `chartX ∩ Z` and `0` on `chartY ∩ Z`. -/
private def indicatorZeroOnChart (i : Fin 2) :
    (twoPointSheaf k).obj.obj (op (twoPointChart k i)) :=
  if i = 0 then
    (SheafOfModules.unitToPushforwardObjUnit
        (twoPointDivisor k).subschemeι.toRingCatSheafHom).val.app
      (op (twoPointChart k i)) (1 : Γ(scheme k, twoPointChart k i))
  else
    0

/-- The local morphisms `ℤ ⟶ (i_* 𝒪_Z)(D₊(xᵢ))` classifying `indicatorZeroOnChart`. -/
private def indicatorZeroOnChartHom (i : Fin 2) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      (twoPointSheaf k).obj.obj (op (twoPointChart k i)) :=
  (AddCommGrpCat.coyonedaObjIsoForget.app
      ((twoPointSheaf k).obj.obj (op (twoPointChart k i)))).inv
    (indicatorZeroOnChart k i)

/-- The local morphisms `1` on `D₊(x)` and `0` on `D₊(y)` agree on overlaps. -/
private theorem indicatorZeroOnChartHom_compatible
    ⦃W : (scheme k).Opens⦄ ⦃i j : Fin 2⦄
    (a : W ⟶ twoPointChart k i) (b : W ⟶ twoPointChart k j)
    (hab : a ≫ twoPointChartι k i = b ≫ twoPointChartι k j) :
    indicatorZeroOnChartHom k i ≫ (twoPointSheaf k).obj.map a.op =
      indicatorZeroOnChartHom k j ≫ (twoPointSheaf k).obj.map b.op := by
  by_cases hij : i = j
  · subst j
    have hab' : a = b := Subsingleton.elim _ _
    subst b
    rfl
  · have hfin : ∀ l : Fin 2, l = 0 ∨ l = 1 :=
      Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
    have hW : W ≤ chartX k ∧ W ≤ chartY k := by
      rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
      · exact (hij rfl).elim
      · exact ⟨leOfHom a, leOfHom b⟩
      · exact ⟨leOfHom b, leOfHom a⟩
      · exact (hij rfl).elim
    letI := twoPointSheaf_subsingleton k hW.1 hW.2
    ext m
    exact Subsingleton.elim _ _

/-- Restriction to a closed component preserves the unit section. -/
private theorem closedSubschemeStructureSheafMap_one {S : Scheme.{u}}
    {I J : S.IdealSheafData} (h : I ≤ J) (U : S.Opens) :
    (closedSubschemeStructureSheafMap h).val.app (op U)
      (1 : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U)) =
        (1 : Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U)) := by
  dsimp only [closedSubschemeStructureSheafMap, SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ModuleCat.comp_apply]
  have h₁ : (SheafOfModules.unitToPushforwardObjUnit
      (inclusion h).toRingCatSheafHom).val.app (op (I.subschemeι ⁻¹ᵁ U))
      (1 : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U)) =
        (1 : Γ(J.subscheme, (inclusion h) ⁻¹ᵁ (I.subschemeι ⁻¹ᵁ U))) := by
    change (inclusion h).app (I.subschemeι ⁻¹ᵁ U) 1 = 1
    exact map_one _
  change ((Modules.pushforwardCongr (inclusion_subschemeι h)).hom.app
      (SheafOfModules.unit J.subscheme.ringCatSheaf)).val.app (op U)
    (((Modules.pushforwardComp (inclusion h) I.subschemeι).hom.app
      (SheafOfModules.unit J.subscheme.ringCatSheaf)).val.app (op U)
      ((SheafOfModules.unitToPushforwardObjUnit
        (inclusion h).toRingCatSheafHom).val.app (op (I.subschemeι ⁻¹ᵁ U))
        (1 : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U)))) =
          (1 : Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U))
  rw [h₁]
  change (J.subscheme.presheaf.map _).hom 1 = 1
  exact map_one _

/-- The section on the zero component is the ring unit. -/
private theorem unitOnZero_eq_one :
    unitOnZero k =
      (1 : Γ((vanishingIdeal (zeroLocus k)).subscheme,
        (vanishingIdeal (zeroLocus k)).subschemeι ⁻¹ᵁ (⊤ : (scheme k).Opens))) := by
  change ((vanishingIdeal (zeroLocus k)).subscheme.presheaf.map _).hom 1 = 1
  exact map_one _

/-- A section of an additive sheaf is determined by its values on the two standard charts. -/
private theorem twoPointSections_ext
    (F : Sheaf (Opens.grothendieckTopology (scheme k)) AddCommGrpCat.{u})
    (a b : F.obj.obj (op ⊤))
    (h : ∀ i, F.obj.map (twoPointChartι k i).op a = F.obj.map (twoPointChartι k i).op b) :
    a = b := by
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op ⊤))).symm.injective
  apply F.property.hom_ext_ofArrows (twoPointChartι k) (twoPointChart_cover_mem k)
  intro i
  ext ⟨n⟩
  change F.obj.map (twoPointChartι k i).op (n • a) =
    F.obj.map (twoPointChartι k i).op (n • b)
  simp only [map_zsmul, h i]

/-- The structure sheaf of a reduced closed subscheme has only the zero section off its support. -/
private theorem vanishingIdeal_sections_subsingleton {S : Scheme.{u}}
    (Z : Closeds S) (U : S.Opens) (h : Disjoint (Z : Set S) (U : Set S)) :
    Subsingleton Γ((vanishingIdeal Z).subscheme, (vanishingIdeal Z).subschemeι ⁻¹ᵁ U) := by
  have hU : (vanishingIdeal Z).subschemeι ⁻¹ᵁ U = ⊥ := by
    apply bot_unique
    intro z hz
    have hZ : (vanishingIdeal Z).subschemeι z ∈ (Z : Set S) := by
      rw [← coe_support_vanishingIdeal, ← range_subschemeι]
      exact ⟨z, rfl⟩
    exact Set.disjoint_left.mp h hZ hz
  rw [hU]
  infer_instance

end AlgebraicGeometry.ProjectiveLine.NonkillableClass
