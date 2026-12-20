/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular
public import ReasLib.GroupTheory.AmalgamatedProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Nagao's theorem for two-by-two matrices over a polynomial ring

For a field `F`, the group `GL(2, F[t])` is the amalgamated free product
of the constant copy of `GL(2, F)` and the upper triangular subgroup over
`F[t]`. Their intersection is the constant copy of the upper triangular
subgroup over `F`.

Polynomial division and a row swap reduce the degree of the lower-left entry
and show that the two subgroups generate the group. A ping-pong argument on
polynomial column vectors, using the relative degrees of their coordinates,
gives injectivity of the comparison map.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapters
  III and IV.
-/

public section

open scoped MatrixGroups Pointwise
open Polynomial

namespace Matrix.GeneralLinearGroup

variable (F : Type*) [Field F]

/-- The constant-coefficient copy of `GL(2, F)` inside `GL(2, F[t])`. -/
@[expose] noncomputable def constantSubgroup : Subgroup (GL (Fin 2) (Polynomial F)) :=
  (Matrix.GeneralLinearGroup.map (Polynomial.C : F →+* Polynomial F)).range

/-- The constant image of the upper triangular subgroup of `GL(2, F)` is the intersection of
the constant copy of `GL(2, F)` with the upper triangular subgroup of `GL(2, F[t])`. -/
theorem map_upperTriangular_eq_inf :
    upperTriangular.map (Matrix.GeneralLinearGroup.map (Polynomial.C : F →+* Polynomial F)) =
      constantSubgroup F ⊓ upperTriangular := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, by simpa [mem_upperTriangular_iff] using ha⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, by simpa [mem_upperTriangular_iff] using ha, rfl⟩

variable {F}

private theorem entry_degree_le_zero {g : GL (Fin 2) (Polynomial F)}
    (hg : g ∈ constantSubgroup F) (i j : Fin 2) : (g i j).degree ≤ 0 := by
  obtain ⟨a, rfl⟩ := hg
  exact degree_C_le

private theorem mem_constant_of_entry_degree {g : GL (Fin 2) (Polynomial F)}
    (hg : ∀ i j, (g i j).degree ≤ 0) : g ∈ constantSubgroup F := by
  refine ⟨Matrix.GeneralLinearGroup.map Polynomial.constantCoeff g, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simpa only [Matrix.GeneralLinearGroup.map_apply, constantCoeff_apply] using
    (eq_C_of_degree_le_zero (hg i j)).symm

private def rowSwap (F : Type*) [Field F] : GL (Fin 2) F :=
  mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two_of])

private theorem transvection_mem (p : Polynomial F) :
    upperRightHom p ∈ upperTriangular := by
  rw [mem_upperTriangular_iff]
  rfl

private theorem factors_generate :
    constantSubgroup F ⊔ (upperTriangular : Subgroup (GL (Fin 2) (Polynomial F))) = ⊤ := by
  let J := constantSubgroup F ⊔ (upperTriangular : Subgroup (GL (Fin 2) (Polynomial F)))
  apply top_unique
  intro g _
  change g ∈ J
  have step (d : WithBot ℕ) (ih : ∀ e < d, ∀ h : GL (Fin 2) (Polynomial F),
      (h 1 0).degree = e → h ∈ J) (a : GL (Fin 2) (Polynomial F))
      (hd : (a 1 0).degree = d) : a ∈ J := by
    by_cases hc : a 1 0 = 0
    · exact (show upperTriangular ≤ J from le_sup_right) (mem_upperTriangular_iff.mpr hc)
    let s := Matrix.GeneralLinearGroup.map (Polynomial.C : F →+* Polynomial F) (rowSwap F)
    let t := upperRightHom (-(a 0 0 / a 1 0))
    have hs : s ∈ J := (show constantSubgroup F ≤ J from le_sup_left) (show s ∈ constantSubgroup F from ⟨rowSwap F, rfl⟩)
    have ht : t ∈ J := (show upperTriangular ≤ J from le_sup_right) (transvection_mem _)
    let b := s * (t * a)
    have hb : b 1 0 = a 0 0 % a 1 0 := by
      change ((s.val * (t.val * a.val)) 1 0) = _
      simp [s, t, rowSwap, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        upperRightHom_apply]
      linear_combination (EuclideanDomain.mod_add_div (a 0 0) (a 1 0)).symm
    have hdeg : (b 1 0).degree < d := by
      rw [hb, ← hd]
      exact degree_mod_lt _ hc
    have hbJ := ih _ hdeg b rfl
    simpa [b, mul_assoc] using J.mul_mem (J.inv_mem ht) (J.mul_mem (J.inv_mem hs) hbJ)
  exact wellFounded_lt.induction (C := fun d => ∀ a : GL (Fin 2) (Polynomial F),
    (a 1 0).degree = d → a ∈ J) (g 1 0).degree step g rfl

private theorem degree_mul_le_of_constant {a p : Polynomial F} (ha : a.degree ≤ 0) :
    (a * p).degree ≤ p.degree := by
  rw [eq_C_of_degree_le_zero ha]
  by_cases h : a.coeff 0 = 0
  · simp [h]
  · rw [degree_C_mul h]

private theorem degree_mul_of_unit {a p : Polynomial F} (ha : IsUnit a) :
    (a * p).degree = p.degree := by
  have ha' := isUnit_iff_degree_eq_zero.mp ha
  have hc : a.coeff 0 ≠ 0 := by
    intro h
    exact ha.ne_zero (by simpa [h] using eq_C_of_degree_eq_zero ha')
  rw [eq_C_of_degree_eq_zero ha', degree_C_mul hc]

private theorem diagonal_isUnit {g : GL (Fin 2) (Polynomial F)} (hg : g ∈ upperTriangular) :
    IsUnit (g 0 0) ∧ IsUnit (g 1 1) := by
  have hd : IsUnit (g 0 0 * g 1 1) := by
    have h := g.det.isUnit
    rwa [val_det_apply, det_fin_two, show g.val 1 0 = 0 from mem_upperTriangular_iff.mp hg,
      mul_zero, sub_zero] at h
  exact (Commute.all _ _).isUnit_mul_iff.mp hd

private theorem upperRight_degree_pos {g : GL (Fin 2) (Polynomial F)}
    (hg : g ∈ upperTriangular) (hc : g ∉ constantSubgroup F) : 0 < (g 0 1).degree := by
  have ⟨ha, hd⟩ := diagonal_isUnit hg
  apply lt_of_not_ge
  intro hb
  apply hc
  apply mem_constant_of_entry_degree
  intro i j
  fin_cases i <;> fin_cases j
  · exact (isUnit_iff_degree_eq_zero.mp ha).le
  · exact hb
  · change (g 1 0).degree ≤ 0
    simp [mem_upperTriangular_iff.mp hg]
  · exact (isUnit_iff_degree_eq_zero.mp hd).le

private theorem triangular_index_ne_two :
    (constantSubgroup F ⊓ upperTriangular).relIndex upperTriangular ≠ 2 := by
  intro h
  obtain ⟨a, _, _, ha⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and.mp h
  let x := upperRightHom (X : Polynomial F)
  let y := upperRightHom ((X : Polynomial F) ^ 2)
  have hx : x ∉ constantSubgroup F ⊓ upperTriangular := by
    intro hx
    have hd := entry_degree_le_zero hx.1 0 1
    change (X : Polynomial F).degree ≤ 0 at hd
    norm_num at hd
  have hy : y ∉ constantSubgroup F ⊓ upperTriangular := by
    intro hy
    have hd := entry_degree_le_zero hy.1 0 1
    change ((X : Polynomial F) ^ 2).degree ≤ 0 at hd
    norm_num at hd
  have hxa := (ha x (transvection_mem _)).resolve_right hx
  have hya := (ha y (transvection_mem _)).resolve_right hy
  have hm : x * y⁻¹ ∈ constantSubgroup F ⊓ upperTriangular := by
    simpa using Subgroup.mul_mem _ hxa (Subgroup.inv_mem _ hya)
  have hd := entry_degree_le_zero hm.1 0 1
  have hxy : x * y⁻¹ = upperRightHom ((X : Polynomial F) - X ^ 2) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  rw [hxy] at hd
  change ((X : Polynomial F) - X ^ 2).degree ≤ 0 at hd
  rw [degree_sub_eq_right_of_degree_lt (by simp), degree_X_pow] at hd
  norm_num at hd

private noncomputable abbrev columnAction : MulAction (GL (Fin 2) (Polynomial F)) (Fin 2 → Polynomial F) :=
  MulAction.compHom _ (toLin : GL (Fin 2) (Polynomial F) ≃* _).toMonoidHom

private theorem column_smul (g : GL (Fin 2) (Polynomial F)) (v : Fin 2 → Polynomial F)
    (i : Fin 2) :
    (@SMul.smul _ _ (columnAction (F := F)).toSMul g v) i =
      g i 0 * v 0 + g i 1 * v 1 := by
  change (g.val *ᵥ v) i = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem factors_comparison_injective :
    Function.Injective (Subgroup.amalgamatedProductComparison
      (constantSubgroup F) (upperTriangular : Subgroup (GL (Fin 2) (Polynomial F)))) := by
  let A := constantSubgroup F
  let B : Subgroup (GL (Fin 2) (Polynomial F)) := upperTriangular
  let S : Set (Fin 2 → Polynomial F) := {v | (v 1).degree < (v 0).degree}
  let T : Set (Fin 2 → Polynomial F) := {v | v 1 ≠ 0 ∧ (v 0).degree ≤ (v 1).degree}
  refine @Subgroup.amalgamatedProduct.comparison_injective_of_pingPong
    _ _ _ columnAction A B ?_ ?_ (fun hi => triangular_index_ne_two hi.2) S T ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply lt_of_le_of_ne inf_le_left
    intro he
    let s := Matrix.GeneralLinearGroup.map (Polynomial.C : F →+* Polynomial F) (rowSwap F)
    have hs : s ∈ A := ⟨rowSwap F, rfl⟩
    have ht : s ∈ A ⊓ B := he.symm ▸ hs
    have hz := mem_upperTriangular_iff.mp ht.2
    change Polynomial.C (1 : F) = 0 at hz
    simp at hz
  · apply lt_of_le_of_ne inf_le_right
    intro he
    have hm : upperRightHom (X : Polynomial F) ∈ A ⊓ B :=
      he.symm ▸ transvection_mem _
    have hd := entry_degree_le_zero hm.1 0 1
    change (X : Polynomial F).degree ≤ 0 at hd
    norm_num at hd
  · exact ⟨![X, 1], by change degree (1 : Polynomial F) < degree (X : Polynomial F); simp⟩
  · exact ⟨![0, 1], by change (1 : Polynomial F) ≠ 0 ∧ degree (0 : Polynomial F) ≤ degree (1 : Polynomial F); simp⟩
  · exact Set.disjoint_left.mpr (fun _ hs ht => hs.not_ge ht.2)
  · rintro ⟨g, ⟨a, rfl⟩⟩ hg _ ⟨v, hv, rfl⟩
    change (v 1).degree < (v 0).degree at hv
    have ha : a 1 0 ≠ 0 := by
      intro hz
      exact hg ⟨⟨a, rfl⟩, mem_upperTriangular_iff.mpr (by simp [hz])⟩
    let g := Matrix.GeneralLinearGroup.map (C : F →+* Polynomial F) a
    let w := @SMul.smul _ _ (columnAction (F := F)).toSMul g v
    change w 1 ≠ 0 ∧ (w 0).degree ≤ (w 1).degree
    dsimp only [w]
    rw [column_smul g v 0, column_smul g v 1]
    simp only [g, Matrix.GeneralLinearGroup.map_apply]
    have hbot : (C (a 1 0) * v 0 + C (a 1 1) * v 1).degree = (v 0).degree := by
      rw [degree_add_eq_left_of_degree_lt, degree_C_mul ha]
      exact (degree_mul_le_of_constant degree_C_le).trans_lt (by rwa [degree_C_mul ha])
    have htop : (C (a 0 0) * v 0 + C (a 0 1) * v 1).degree ≤ (v 0).degree :=
      (degree_add_le _ _).trans (max_le (degree_mul_le_of_constant degree_C_le)
        ((degree_mul_le_of_constant degree_C_le).trans hv.le))
    refine ⟨fun hz => ?_, htop.trans_eq hbot.symm⟩
    rw [hz, degree_zero] at hbot
    exact (not_lt_of_ge (by rw [← hbot]; exact bot_le)) hv
  · rintro ⟨g, hB⟩ hg _ ⟨v, hv, rfl⟩
    change v 1 ≠ 0 ∧ (v 0).degree ≤ (v 1).degree at hv
    have ⟨ha, hd⟩ := diagonal_isUnit hB
    have hb := upperRight_degree_pos hB (fun hc => hg ⟨hc, hB⟩)
    have hmul : (v 1).degree < (g 0 1 * v 1).degree := by
      rw [Polynomial.degree_mul]
      rw [degree_eq_natDegree hv.1, degree_eq_natDegree (ne_zero_of_degree_gt hb)]
      have hp := natDegree_pos_iff_degree_pos.mpr hb
      exact_mod_cast (show (v 1).natDegree < (g 0 1).natDegree + (v 1).natDegree by omega)
    let w := @SMul.smul _ _ (columnAction (F := F)).toSMul g v
    change (w 1).degree < (w 0).degree
    dsimp only [w]
    rw [column_smul g v 0, column_smul g v 1]
    simp only [mem_upperTriangular_iff.mp hB, zero_mul, zero_add, degree_mul_of_unit hd]
    rw [degree_add_eq_right_of_degree_lt ((degree_mul_of_unit ha).trans_lt (hv.2.trans_lt hmul))]
    exact hmul
  · rintro ⟨g, hC, hB⟩ _ ⟨v, hv, rfl⟩
    change (v 1).degree < (v 0).degree at hv
    have ⟨ha, hd⟩ := diagonal_isUnit hB
    let w := @SMul.smul _ _ (columnAction (F := F)).toSMul g v
    change (w 1).degree < (w 0).degree
    dsimp only [w]
    rw [column_smul g v 0, column_smul g v 1]
    simp only [mem_upperTriangular_iff.mp hB, zero_mul, zero_add, degree_mul_of_unit hd]
    rw [degree_add_eq_left_of_degree_lt
      ((degree_mul_le_of_constant (entry_degree_le_zero hC 0 1)).trans_lt
        (hv.trans_eq (degree_mul_of_unit ha).symm)), degree_mul_of_unit ha]
    exact hv
  · rintro ⟨g, hC, hB⟩ _ ⟨v, hv, rfl⟩
    change v 1 ≠ 0 ∧ (v 0).degree ≤ (v 1).degree at hv
    have ⟨ha, hd⟩ := diagonal_isUnit hB
    let w := @SMul.smul _ _ (columnAction (F := F)).toSMul g v
    change w 1 ≠ 0 ∧ (w 0).degree ≤ (w 1).degree
    dsimp only [w]
    rw [column_smul g v 0, column_smul g v 1]
    simp only [mem_upperTriangular_iff.mp hB, zero_mul, zero_add, degree_mul_of_unit hd]
    exact ⟨mul_ne_zero hd.ne_zero hv.1, (degree_add_le _ _).trans
      (max_le ((degree_mul_of_unit ha).trans_le hv.2)
        (degree_mul_le_of_constant (entry_degree_le_zero hC 0 1)))⟩

/-- The canonical comparison from the amalgamated free product of the constant copy of
`GL(2, F)` and the upper triangular subgroup of `GL(2, F[t])` over their intersection
is bijective. The intersection is the constant copy of the upper triangular subgroup of
`GL(2, F)`. -/
theorem nagao_comparison_bijective (F : Type*) [Field F] :
    Function.Bijective
      (Subgroup.amalgamatedProductComparison (constantSubgroup F)
        (upperTriangular : Subgroup (GL (Fin 2) (Polynomial F)))) :=
  ⟨factors_comparison_injective,
    MonoidHom.range_eq_top.mp ((Subgroup.amalgamatedProduct.comparison_range _ _).trans
      factors_generate)⟩

end Matrix.GeneralLinearGroup
