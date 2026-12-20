/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The group in which a generator centralizes a square

For the presentation `⟨x, y | x⁻¹ y² x = y²⟩`, this file studies the normal
closures of `x` and `z = xy`. Each is free of rank two, and their intersection
is the commutator subgroup, which has a free basis indexed by the integers.

The proof uses a semidirect product in which the image of `y` swaps two free
generators, and an automorphism of the presented group that sends `x` to `xy`
and fixes `y`.
-/

@[expose] public section

universe u

namespace CentralizingSquare

/-- The two generators of the presentation with relation `x⁻¹ y² x = y²`. -/
inductive CentralizingSquareGenerator
  | x
  | y
  deriving DecidableEq

open CentralizingSquareGenerator

/-- The relator `x⁻¹ y² x y⁻²` defining the presentation. -/
abbrev relator : FreeGroup CentralizingSquareGenerator :=
  (FreeGroup.of x)⁻¹ * FreeGroup.of y ^ (2 : ℕ) * FreeGroup.of x * (FreeGroup.of y ^ (2 : ℕ))⁻¹

/-- The presented group `<x, y | x⁻¹ y² x = y²>`. -/
abbrev Group : Type := PresentedGroup ({relator} : Set (FreeGroup CentralizingSquareGenerator))

/-- The image of the generator `x` in the presented group. -/
abbrev x : Group := PresentedGroup.of CentralizingSquareGenerator.x

/-- The image of the generator `y` in the presented group. -/
abbrev y : Group := PresentedGroup.of CentralizingSquareGenerator.y

/-- The element `z = xy` in the presented group. -/
abbrev z : Group := x * y

/-- The normal closure of `x` in the presented group. -/
abbrev normalClosureX : Subgroup Group := Subgroup.normalClosure ({x} : Set Group)

/-- The normal closure of `z = xy` in the presented group. -/
abbrev normalClosureZ : Subgroup Group := Subgroup.normalClosure ({z} : Set Group)

private theorem square_commutes_x : Commute (y ^ 2) x := by
  have h : x⁻¹ * y ^ 2 * x = y ^ 2 :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (by exact Set.mem_singleton _)
  calc
    y ^ 2 * x = x * (x⁻¹ * y ^ 2 * x) := by simp [mul_assoc]
    _ = x * y ^ 2 := by rw [h]

private def swapBasis : MulAut (FreeGroup Bool) :=
  FreeGroup.freeGroupCongr (Equiv.swap false true)

private def swapAction : Multiplicative ℤ →* MulAut (FreeGroup Bool) :=
  zpowersHom _ swapBasis

private abbrev SquareModel := (FreeGroup Bool) ⋊[swapAction] (Multiplicative ℤ)

private def modelY : SquareModel := SemidirectProduct.inr (Multiplicative.ofAdd 1)

private theorem swapBasis_sq : swapBasis ^ 2 = 1 := by
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro i
  cases i <;> simp [swapBasis, pow_two, MulAut.mul_apply]

private def toSquareModel : Group →* SquareModel :=
  PresentedGroup.toGroup (f := fun
    | .x => SemidirectProduct.inl (FreeGroup.of false)
    | .y => modelY) (by
      intro r hr
      obtain rfl := Set.mem_singleton_iff.mp hr
      simp only [relator, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      have hact : swapAction ((Multiplicative.ofAdd 1 : Multiplicative ℤ) ^ 2) = 1 := by
        rw [map_pow]
        exact swapBasis_sq
      have h := SemidirectProduct.inl_aut (φ := swapAction)
        ((Multiplicative.ofAdd 1 : Multiplicative ℤ) ^ 2) (FreeGroup.of false)
      rw [hact] at h
      simp only [MulAut.one_apply, map_inv, map_pow] at h
      change SemidirectProduct.inl (FreeGroup.of false) =
        modelY ^ 2 * SemidirectProduct.inl (FreeGroup.of false) * (modelY ^ 2)⁻¹ at h
      rw [mul_assoc ((SemidirectProduct.inl (FreeGroup.of false) : SquareModel)⁻¹), mul_assoc ((SemidirectProduct.inl (FreeGroup.of false) : SquareModel)⁻¹), ← h, inv_mul_cancel])

private def squareBasisElements (i : Bool) : Group :=
  if i then y * x * y⁻¹ else x

private theorem squareBasis_lift_injective :
    Function.Injective (FreeGroup.lift squareBasisElements) := by
  have hcomp : toSquareModel.comp (FreeGroup.lift squareBasisElements) =
      SemidirectProduct.inl := by
    apply FreeGroup.ext_hom
    intro i
    cases i
    · change toSquareModel (FreeGroup.lift squareBasisElements (FreeGroup.of false)) = _
      rw [FreeGroup.lift_apply_of]
      exact PresentedGroup.toGroup.of _
    · rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      change toSquareModel (y * x * y⁻¹) = _
      rw [map_mul, map_mul, map_inv]
      change modelY * SemidirectProduct.inl (FreeGroup.of false) * modelY⁻¹ = _
      rw [modelY, ← map_inv, ← SemidirectProduct.inl_aut]
      rfl
  exact Function.Injective.of_comp (hcomp ▸ SemidirectProduct.inl_injective
    (φ := swapAction))

private theorem squareBasis_range :
    (FreeGroup.lift squareBasisElements).range = normalClosureX := by
  rw [FreeGroup.range_lift_eq_closure]
  let K := Subgroup.closure (Set.range squareBasisElements)
  have hx : x ∈ K := Subgroup.subset_closure ⟨false, rfl⟩
  have hyx : y * (y * x * y⁻¹) * y⁻¹ = x := by
    calc
      _ = y ^ 2 * x * (y ^ 2)⁻¹ := by rw [pow_two]; group
      _ = x := by rw [square_commutes_x.eq, mul_assoc, mul_inv_cancel, mul_one]
  have hnormal : K.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    intro g _
    apply PresentedGroup.generated_by _
    intro i
    cases i
    · exact Subgroup.le_normalizer hx
    · apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
      rw [MonoidHom.map_closure]
      congr 1
      rw [← Set.range_comp]
      ext a
      constructor
      · rintro ⟨i, rfl⟩
        cases i
        · exact ⟨true, rfl⟩
        · exact ⟨false, hyx.symm⟩
      · rintro ⟨i, rfl⟩
        cases i
        · exact ⟨true, hyx⟩
        · exact ⟨false, rfl⟩
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro _ ⟨i, rfl⟩
    have hx' : x ∈ normalClosureX := Subgroup.subset_normalClosure (by simp)
    cases i
    · exact hx'
    · exact Subgroup.Normal.conj_mem inferInstance x hx' y
  · intro g hg
    obtain rfl := Set.mem_singleton_iff.mp hg
    exact hx

private noncomputable def squareBasisEquiv : FreeGroup Bool ≃* normalClosureX :=
  (MonoidHom.ofInjective squareBasis_lift_injective).trans
    (MulEquiv.subgroupCongr squareBasis_range)

private theorem squareBasisEquiv_of (i : Bool) :
    (squareBasisEquiv (FreeGroup.of i) : Group) = squareBasisElements i :=
  FreeGroup.lift_apply_of

private def signedExponent : Group →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun
    | .x => Multiplicative.ofAdd 1
    | .y => Multiplicative.ofAdd (-1)) (by
      intro r hr
      obtain rfl := Set.mem_singleton_iff.mp hr
      simp [relator, mul_right_comm])

/-- The normal closure of `x` has a free basis indexed by `Fin 2`. -/
theorem x_normalClosure_has_basis_fin_two :
    Nonempty (FreeGroupBasis (Fin 2) normalClosureX) := by

  exact ⟨((FreeGroupBasis.ofFreeGroup Bool).map squareBasisEquiv).reindex
    (Fintype.equivOfCardEq (by decide : Fintype.card Bool = Fintype.card (Fin 2)))⟩

private def changeX (t : Group) (ht : Commute (y ^ 2) t) : Group →* Group :=
  PresentedGroup.toGroup (f := fun
    | .x => x * t
    | .y => y) (by
      intro r hr
      obtain rfl := Set.mem_singleton_iff.mp hr
      have h := (square_commutes_x.mul_right ht).eq
      simp only [relator, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      rw [mul_assoc ((x * t)⁻¹), h, ← mul_assoc ((x * t)⁻¹), inv_mul_cancel, one_mul, mul_inv_cancel])

@[simp] private theorem changeX_x (t : Group) (ht) :
    changeX t ht x = x * t :=
  PresentedGroup.toGroup.of _

@[simp] private theorem changeX_y (t : Group) (ht) :
    changeX t ht y = y :=
  PresentedGroup.toGroup.of _

private theorem hom_ext {f g : Group →* Group} (hx : f x = g x) (hy : f y = g y) :
    f = g := by
  apply MonoidHom.ext
  intro a
  exact PresentedGroup.generated_by _ (MonoidHom.eqLocus f g) (fun
    | .x => hx
    | .y => hy) a

private def shear : Group ≃* Group :=
  MonoidHom.toMulEquiv (changeX y ((Commute.refl y).pow_left 2))
    (changeX y⁻¹ (((Commute.refl y).pow_left 2).inv_right))
    (hom_ext (by simp [mul_assoc]) (by simp))
    (hom_ext (by simp [mul_assoc]) (by simp))

private theorem normalClosureX_map_shear :
    normalClosureX.map shear.toMonoidHom = normalClosureZ := by
  rw [Subgroup.map_normalClosure _ shear.toMonoidHom shear.surjective, Set.image_singleton]
  change Subgroup.normalClosure {changeX y ((Commute.refl y).pow_left 2) x} = normalClosureZ
  rw [changeX_x]

/-- The normal closure of `z = xy` has a free basis indexed by `Fin 2`. -/
theorem z_normalClosure_has_basis_fin_two :
    Nonempty (FreeGroupBasis (Fin 2) normalClosureZ) := by
  obtain ⟨b⟩ := x_normalClosure_has_basis_fin_two
  exact ⟨b.map ((shear.subgroupMap normalClosureX).trans
    (MulEquiv.subgroupCongr normalClosureX_map_shear))⟩

/-- The intersection of the normal closures of `x` and `z = xy` is the commutator subgroup. -/
theorem x_normalClosure_inf_z_normalClosure_eq_commutator :
    normalClosureX ⊓ normalClosureZ = commutator Group := by
  let π := QuotientGroup.mk' normalClosureX
  have hπx : π x = 1 := (QuotientGroup.eq_one_iff (N := normalClosureX) x).mpr (Subgroup.subset_normalClosure (by simp))
  have hcyc : IsCyclic (Group ⧸ normalClosureX) := by
    apply isCyclic_iff_exists_zpowers_eq_top.mpr
    refine ⟨π y, top_unique fun a _ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective normalClosureX a
    exact PresentedGroup.generated_by _ ((Subgroup.zpowers (π y)).comap π) (fun
      | .x => by change π x ∈ Subgroup.zpowers (π y); rw [hπx]; exact Subgroup.one_mem _
      | .y => Subgroup.mem_zpowers _) g
  have hcommX : commutator Group ≤ normalClosureX := by
    letI : IsMulCommutative (Group ⧸ normalClosureX) := inferInstance
    intro g hg
    have hh : π g ∈ (commutator Group).map π := ⟨g, hg, rfl⟩
    have hr : π.range = ⊤ := MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
    rw [map_commutator_eq, hr, ← commutator_def, commutator_eq_bot] at hh
    exact (QuotientGroup.eq_one_iff (N := normalClosureX) g).mp (Subgroup.mem_bot.mp hh)
  have hcommZ : commutator Group ≤ normalClosureZ := by
    have hh := Subgroup.map_mono (f := shear.toMonoidHom) hcommX
    rw [map_commutator_eq, (show shear.toMonoidHom.range = ⊤ from MonoidHom.range_eq_top.mpr shear.surjective), ← commutator_def,
      normalClosureX_map_shear] at hh
    exact hh
  refine le_antisymm ?_ (le_inf hcommX hcommZ)
  intro g hg
  let f := signedExponent
  have hfx : f x = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of _
  have hfy : f y = Multiplicative.ofAdd (-1) := PresentedGroup.toGroup.of _
  have hfg : f g = 1 := by
    apply Subgroup.normalClosure_le_normal (N := f.ker) ?_ hg.2
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    change f (x * y) = 1
    rw [map_mul, hfx, hfy]
    decide
  let ab : Group →* Abelianization Group := Abelianization.of
  have habg : ab g ∈ normalClosureX.map ab := ⟨g, hg.1, rfl⟩
  rw [Subgroup.map_normalClosure _ ab (QuotientGroup.mk'_surjective _), Set.image_singleton,
    ← Subgroup.normalClosure_closure_eq_normalClosure, ← Subgroup.zpowers_eq_closure,
    Subgroup.normalClosure_eq_self] at habg
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp habg
  have hk' := congrArg (Abelianization.lift f) hk
  change Abelianization.lift f (Abelianization.of x ^ k) =
    Abelianization.lift f (Abelianization.of g) at hk'
  rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of, hfx, hfg] at hk'
  have hk0 : k = 0 := by
    simpa using congrArg Multiplicative.toAdd hk'
  rw [hk0, zpow_zero] at hk
  exact Abelianization.ker_of Group ▸ (show g ∈ ab.ker from hk.symm)

private def integerShift : Equiv.Perm ℤ where
  toFun n := n + 1
  invFun n := n - 1
  left_inv n := by simp
  right_inv n := by simp

private def integerShiftAction : Multiplicative ℤ →* MulAut (FreeGroup ℤ) :=
  zpowersHom _ (FreeGroup.freeGroupCongr integerShift)

private abbrev InfiniteModel := (FreeGroup ℤ) ⋊[integerShiftAction] (Multiplicative ℤ)

private def shiftGenerator : InfiniteModel := SemidirectProduct.inr (Multiplicative.ofAdd 1)

private def infiniteModelMap : FreeGroup Bool →* InfiniteModel :=
  FreeGroup.lift fun i ↦ if i then SemidirectProduct.inl (FreeGroup.of 0) * shiftGenerator
    else shiftGenerator

private theorem shiftAction_of (n k : ℤ) :
    integerShiftAction (Multiplicative.ofAdd n) (FreeGroup.of k) = FreeGroup.of (k + n) := by
  have hpos (m : ℕ) (k : ℤ) :
      ((FreeGroup.freeGroupCongr integerShift : MulAut (FreeGroup ℤ)) ^ m) (FreeGroup.of k) =
        FreeGroup.of (k + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih]
      change FreeGroup.of (k + (m : ℤ) + 1) = _
      congr 1
      omega
  have hneg (m : ℕ) (k : ℤ) :
      (((FreeGroup.freeGroupCongr integerShift : MulAut (FreeGroup ℤ))⁻¹) ^ m)
          (FreeGroup.of k) = FreeGroup.of (k - m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih]
      change FreeGroup.of (k - (m : ℤ) - 1) = _
      congr 1
      omega
  cases n with
  | ofNat n => simpa [integerShiftAction, zpowersHom] using hpos n k
  | negSucc n =>
    change ((FreeGroup.freeGroupCongr integerShift : MulAut (FreeGroup ℤ)) ^ (Int.negSucc n))
      (FreeGroup.of k) = _
    rw [zpow_negSucc, ← inv_pow]
    convert hneg (n + 1) k using 2
    omega

private theorem modelProjection :
    SemidirectProduct.rightHom.comp infiniteModelMap =
      signedExponent.comp (normalClosureX.subtype.comp squareBasisEquiv.toMonoidHom) := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
    squareBasisEquiv_of, infiniteModelMap, FreeGroup.lift_apply_of]
  have hx : signedExponent x = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of _
  cases i <;> simp [squareBasisElements, shiftGenerator, hx]

private noncomputable def commutatorToModel : commutator Group →* InfiniteModel :=
  infiniteModelMap.comp (squareBasisEquiv.symm.toMonoidHom.comp
    (Subgroup.inclusion (x_normalClosure_inf_z_normalClosure_eq_commutator ▸
      (inf_le_left : normalClosureX ⊓ normalClosureZ ≤ normalClosureX))))

private theorem commutatorToModel_right (g : commutator Group) :
    SemidirectProduct.rightHom (commutatorToModel g) = 1 := by
  unfold commutatorToModel
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change (SemidirectProduct.rightHom.comp infiniteModelMap) _ = 1
  rw [modelProjection]
  simpa using (Abelianization.commutator_subset_ker signedExponent g.property)

private noncomputable def commutatorToFree : commutator Group →* FreeGroup ℤ where
  toFun g := (commutatorToModel g).left
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by
    rw [map_mul]
    change _ * integerShiftAction (SemidirectProduct.rightHom (commutatorToModel g)) _ = _
    rw [commutatorToModel_right, map_one, MulAut.one_apply]

private theorem commutatorToFree_surjective : Function.Surjective commutatorToFree := by
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  rw [← FreeGroup.closure_range_of ℤ, Subgroup.closure_le]
  rintro _ ⟨n, rfl⟩
  let w : FreeGroup Bool := FreeGroup.of false ^ n *
    (FreeGroup.of true * (FreeGroup.of false)⁻¹) * (FreeGroup.of false ^ n)⁻¹
  let g : Group := squareBasisEquiv w
  have hg : g ∈ commutator Group := by
    rw [← Abelianization.ker_of Group]
    change Abelianization.of g = 1
    change (Abelianization.of (G := Group)).comp
      (normalClosureX.subtype.comp squareBasisEquiv.toMonoidHom) w = 1
    simp [w, squareBasisEquiv_of, squareBasisElements, mul_comm]
  refine ⟨⟨g, hg⟩, ?_⟩
  change (infiniteModelMap (squareBasisEquiv.symm (⟨g, (squareBasisEquiv w).property⟩ :
    normalClosureX))).left = _
  rw [show (⟨g, (squareBasisEquiv w).property⟩ : normalClosureX) = squareBasisEquiv w from rfl,
    MulEquiv.symm_apply_apply]
  have he : infiniteModelMap w = SemidirectProduct.inl (FreeGroup.of n) := by
    simp only [w, map_mul, map_inv, map_zpow, infiniteModelMap, FreeGroup.lift_apply_of,
      Bool.false_eq_true, ite_false, ite_true, mul_inv_cancel_right]
    rw [shiftGenerator, ← map_zpow, ← map_inv, ← SemidirectProduct.inl_aut]
    rw [show (Multiplicative.ofAdd 1 : Multiplicative ℤ) ^ n = Multiplicative.ofAdd n by
      apply Multiplicative.toAdd.injective
      rw [Int.toAdd_zpow]
      exact one_mul n,
      shiftAction_of, zero_add]
  rw [he, SemidirectProduct.left_inl]

/-- The commutator subgroup has a free basis indexed by an infinite type. -/
theorem commutator_has_infinite_free_basis :
    ∃ ι : Type u, Infinite ι ∧ Nonempty (FreeGroupBasis ι (commutator Group)) := by
  have hnfg : ¬ Group.FG (FreeGroup ℤ) := by
    intro h
    have hAb : Group.FG (Abelianization (FreeGroup ℤ)) :=
      Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
    letI : AddGroup.FG (FreeAbelianGroup ℤ) := AddGroup.fg_iff_mul_fg.mpr hAb
    letI : Module.Finite ℤ (FreeAbelianGroup ℤ) := Module.Finite.iff_addGroup_fg.mpr inferInstance
    exact (Module.Finite.finite_basis (FreeAbelianGroup.basis ℤ)).false
  letI : IsFreeGroup normalClosureX := (IsFreeGroup.ofMulEquiv squareBasisEquiv)
  let K := (commutator Group).comap normalClosureX.subtype
  let e : K ≃* commutator Group :=
    Subgroup.subgroupOfEquivOfLe (x_normalClosure_inf_z_normalClosure_eq_commutator ▸
      (inf_le_left : normalClosureX ⊓ normalClosureZ ≤ normalClosureX))
  letI : IsFreeGroup (commutator Group) := IsFreeGroup.ofMulEquiv e
  let b := IsFreeGroup.basis (commutator Group)
  have hi : Infinite (IsFreeGroup.Generators (commutator Group)) := by
    apply not_finite_iff_infinite.mp
    intro h
    letI : Group.FG (commutator Group) :=
      Group.fg_of_surjective (f := b.repr.symm.toMonoidHom) b.repr.symm.surjective
    exact hnfg (Group.fg_of_surjective commutatorToFree_surjective)
  exact ⟨ULift.{u} _, inferInstance, ⟨b.reindex Equiv.ulift.symm⟩⟩

end CentralizingSquare
