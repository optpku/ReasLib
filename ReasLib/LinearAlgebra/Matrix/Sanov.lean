/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import ReasLib.Algebra.Group.FreeGroup.ClosureBasis
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Sanov's theorem for integral shears

The upper and lower unitriangular matrices with off-diagonal entry
`2` freely generate their subgroup of `SL(2, ℤ)`. The proof applies the
ping-pong lemma to the two sets of integer vectors on which one coordinate
has strictly larger absolute value than the other. A nonzero power of
either shear sends the other shear's set into its own.
-/

@[expose] public section

open scoped MatrixGroups Pointwise
open Cardinal

namespace Matrix.SpecialLinearGroup

/-- The determinant of the upper-unitriangular matrix `!![1, 2; 0, 1]` is `1`. -/
theorem det_sanovUpper : Matrix.det (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  norm_num [Matrix.det_fin_two_of]

/-- The upper shear `!![1, 2; 0, 1]` as an element of `SL(2, ℤ)`. -/
def sanovUpper : SL(2, ℤ) :=
  ⟨!![1, 2; 0, 1], det_sanovUpper⟩

/-- The determinant of the lower-unitriangular matrix `!![1, 0; 2, 1]` is `1`. -/
theorem det_sanovLower : Matrix.det (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  norm_num [Matrix.det_fin_two_of]

/-- The lower shear `!![1, 0; 2, 1]` as an element of `SL(2, ℤ)`. -/
def sanovLower : SL(2, ℤ) :=
  ⟨!![1, 0; 2, 1], det_sanovLower⟩

private theorem transvection_two_zpow {i j : Fin 2} (h : i ≠ j) (n : ℤ) :
    (transvection h (2 : ℤ)) ^ n = transvection h (2 * n) := by
  let f : Multiplicative ℤ →* SL(2, ℤ) :=
    { toFun := fun a => transvection h a.toAdd
      map_one' := transvection_coeff_zero h
      map_mul' := fun a b => transvection_add h a.toAdd b.toAdd }
  change f (Multiplicative.ofAdd 2) ^ n = _
  rw [← f.map_zpow]
  change transvection h ((Multiplicative.ofAdd (2 : ℤ) ^ n).toAdd) = _
  rw [Int.toAdd_zpow]
  rfl

private theorem sanovUpper_zpow_smul (n : ℤ) (v : Fin 2 → ℤ) :
    ((sanovUpper ^ n • v) 0 = v 0 + (2 * n) * v 1) ∧
      ((sanovUpper ^ n • v) 1 = v 1) := by
  have h : sanovUpper = transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, transvection_two_zpow]
  simp [SpecialLinearGroup.smul_def, transvection_coe, Matrix.add_mulVec,
    Matrix.single_mulVec_eq]

private theorem sanovLower_zpow_smul (n : ℤ) (v : Fin 2 → ℤ) :
    ((sanovLower ^ n • v) 1 = v 1 + (2 * n) * v 0) ∧
      ((sanovLower ^ n • v) 0 = v 0) := by
  have h : sanovLower = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, transvection_two_zpow]
  simp [SpecialLinearGroup.smul_def, transvection_coe, Matrix.add_mulVec,
    Matrix.single_mulVec_eq]

private theorem abs_lt_abs_add_shear {x y n : ℤ} (hxy : |x| < |y|) (hn : n ≠ 0) :
    |y| < |x + (2 * n) * y| := by
  have hscale : 2 * |y| ≤ |(2 * n) * y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by decide : 0 ≤ (2 : ℤ))]
    exact mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left (Int.one_le_abs hn) (by decide : 0 ≤ (2 : ℤ)))
      (abs_nonneg y)
  have htriangle := abs_add_le (x + (2 * n) * y) (-x)
  rw [add_neg_cancel_comm, abs_neg] at htriangle
  omega

/-- The integral shears `!![1, 2; 0, 1]` and `!![1, 0; 2, 1]` form a free basis of
the subgroup of `SL(2, ℤ)` they generate. -/
theorem isFreeGroupBasis_sanov :
    IsFreeGroupBasis
      {g : Subgroup.closure ({sanovUpper, sanovLower} : Set SL(2, ℤ)) |
        (g : SL(2, ℤ)) ∈ ({sanovUpper, sanovLower} : Set SL(2, ℤ))} := by
  classical
  let S : Set SL(2, ℤ) := {sanovUpper, sanovLower}
  change IsFreeGroupBasis {g : Subgroup.closure S | (g : SL(2, ℤ)) ∈ S}
  apply (closure_preimage_isFreeGroupBasis_iff_injective_lift S).2
  let f : S → FreeGroup Unit →* SL(2, ℤ) := fun i => FreeGroup.lift fun _ => i.val
  have hfactor : FreeGroup.lift (Subtype.val : S → SL(2, ℤ)) =
      (Monoid.CoprodI.lift f).comp (freeGroupEquivCoprodI (ι := S)).toMonoidHom := by
    ext i
    simp [f]
  rw [hfactor, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  let upper : S := ⟨sanovUpper, by simp [S]⟩
  let lower : S := ⟨sanovLower, by simp [S]⟩
  have hne : sanovUpper ≠ sanovLower := by
    intro h
    have hentry := congrArg (fun m : SL(2, ℤ) => m.val 0 1) h
    change (2 : ℤ) = 0 at hentry
    exact (by decide : (2 : ℤ) ≠ 0) hentry
  have hlower : lower.val ≠ sanovUpper := hne.symm
  have generators (i : S) : i = upper ∨ i = lower := by
    rcases (show i.val = sanovUpper ∨ i.val = sanovLower by
        simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using i.property)
      with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  -- A nonzero power of one shear sends the other shear's strict coordinate cone into its own.
  let upperCone : Set (Fin 2 → ℤ) := {v | |v 1| < |v 0|}
  let lowerCone : Set (Fin 2 → ℤ) := {v | |v 0| < |v 1|}
  let cone (i : S) : Set (Fin 2 → ℤ) := if i.val = sanovUpper then upperCone else lowerCone
  have hupperCone : cone upper = upperCone := ite_eq_left rfl
  have hlowerCone : cone lower = lowerCone := ite_eq_right hlower
  have hdisjoint : Disjoint upperCone lowerCone := by
    rw [Set.disjoint_left]
    intro v hv hv'
    exact lt_asymm (show |v 1| < |v 0| from hv) (show |v 0| < |v 1| from hv')
  have hS : Nontrivial S := nontrivial_of_ne upper lower fun h =>
    hne (congrArg Subtype.val h)
  refine @Monoid.CoprodI.lift_injective_of_ping_pong S _ _ _ _ f ?_ _ _ cone ?_ ?_ ?_ hS
  · right
    refine ⟨upper, ?_⟩
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact natCast_le_aleph0
  · intro i
    rcases generators i with rfl | rfl
    · rw [hupperCone]
      exact ⟨![1, 0], by change |(0 : ℤ)| < |(1 : ℤ)|; decide⟩
    · rw [hlowerCone]
      exact ⟨![0, 1], by change |(0 : ℤ)| < |(1 : ℤ)|; decide⟩
  · intro i j hij
    rcases generators i with rfl | rfl <;> rcases generators j with rfl | rfl
    · exact (hij rfl).elim
    · simpa only [Function.onFun, hupperCone, hlowerCone] using hdisjoint
    · simpa only [Function.onFun, hupperCone, hlowerCone] using hdisjoint.symm
    · exact (hij rfl).elim
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n h
    change FreeGroup.of () ^ n ≠ 1 at h
    have hn : n ≠ 0 := by
      rintro rfl
      exact h (zpow_zero _)
    change (FreeGroup.lift (fun _ : Unit => i.val) (FreeGroup.of () ^ n)) • cone j ⊆ cone i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    rcases generators i with rfl | rfl <;> rcases generators j with rfl | rfl
    · exact (hij rfl).elim
    · rw [hupperCone, hlowerCone, Set.smul_set_subset_iff]
      intro v hv
      change |v 0| < |v 1| at hv
      change |(sanovUpper ^ n • v) 1| < |(sanovUpper ^ n • v) 0|
      rw [(sanovUpper_zpow_smul n v).1, (sanovUpper_zpow_smul n v).2]
      exact abs_lt_abs_add_shear hv hn
    · rw [hlowerCone, hupperCone, Set.smul_set_subset_iff]
      intro v hv
      change |v 1| < |v 0| at hv
      change |(sanovLower ^ n • v) 0| < |(sanovLower ^ n • v) 1|
      rw [(sanovLower_zpow_smul n v).1, (sanovLower_zpow_smul n v).2]
      exact abs_lt_abs_add_shear hv hn
    · exact (hij rfl).elim

end Matrix.SpecialLinearGroup
