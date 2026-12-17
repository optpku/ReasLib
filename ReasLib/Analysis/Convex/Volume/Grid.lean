/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.BoxIntegral.Partition.Split
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Grids for the multiplicative Brunn–Minkowski inequality

A grid set is contained in a half-open box and membership there is determined by
finitely many coordinate tests. Cutting either side by another coordinate test
preserves this representation. The test used for the cut can be forgotten.
-/

public section

noncomputable section

open Set MeasureTheory BoxIntegral
open scoped ENNReal Topology

namespace BrunnMinkowski

variable {ι : Type*} [Fintype ι]

/-- A set described by the indicated coordinate tests inside some bounding box. -/
@[expose] def Grid (s : Finset (ι × ℝ)) (A : Set (ι → ℝ)) : Prop :=
  ∃ I : WithBot (Box ι), A ⊆ ↑I ∧
    ∀ x ∈ A, ∀ y ∈ (I : Set (ι → ℝ)),
      (∀ p ∈ s, x p.1 ≤ p.2 ↔ y p.1 ≤ p.2) → y ∈ A

variable {s t : Finset (ι × ℝ)} {A B C : Set (ι → ℝ)}

omit [Fintype ι] in
theorem grid_empty (s : Finset (ι × ℝ)) : Grid s ∅ :=
  ⟨⊥, empty_subset _, by simp⟩

omit [Fintype ι] in
theorem Grid.box_of_nonempty (h : Grid ∅ A) (hne : A.Nonempty) :
    ∃ I : Box ι, A = ↑I := by
  obtain ⟨I, hI, hm⟩ := h
  rcases hne with ⟨x, hx⟩
  cases I with
  | bot => exact False.elim (show x ∈ (∅ : Set (ι → ℝ)) from hI hx)
  | coe I => exact ⟨I, Subset.antisymm hI fun y hy => hm x hx y hy (by simp)⟩

omit [Fintype ι] in
theorem Grid.cut (h : Grid s A) (i : ι) (c : ℝ)
    (hst : ∀ p ∈ s, p = (i,c) ∨ p ∈ t) :
    Grid t (A ∩ {x | x i ≤ c}) ∧ Grid t (A ∩ {x | c < x i}) := by
  obtain ⟨I, hI, hm⟩ := h
  cases I with
  | bot =>
    have he : A = ∅ := subset_empty_iff.mp hI
    simp only [he, empty_inter]
    exact ⟨grid_empty _, grid_empty _⟩
  | coe I =>
    constructor
    · refine ⟨I.splitLower i c, ?_⟩
      rw [Box.coe_splitLower]
      refine ⟨fun _ hz => ⟨hI hz.1, hz.2⟩, ?_⟩
      intro x hx y hy he
      refine ⟨hm x hx.1 y hy.1 ?_, hy.2⟩
      intro p hp
      rcases hst p hp with rfl | ht
      · exact iff_of_true hx.2 hy.2
      · exact he p ht
    · refine ⟨I.splitUpper i c, ?_⟩
      rw [Box.coe_splitUpper]
      refine ⟨fun _ hz => ⟨hI hz.1, hz.2⟩, ?_⟩
      intro x hx y hy he
      refine ⟨hm x hx.1 y hy.1 ?_, hy.2⟩
      intro p hp
      rcases hst p hp with rfl | ht
      · exact iff_of_false (not_le_of_gt hx.2) (not_le_of_gt hy.2)
      · exact he p ht

/-- The mixed side lengths themselves define a box of convex combinations. -/
theorem box_bound (I J : Box ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hC : volume C ≠ ⊤)
    (h : ∀ x ∈ I, ∀ y ∈ J, a • x + b • y ∈ C) :
    volume.real (I : Set (ι → ℝ)) ^ a * volume.real (J : Set (ι → ℝ)) ^ b ≤ volume.real C := by
  let l := fun i => a * I.lower i + b * J.lower i
  let u := fun i => a * I.upper i + b * J.upper i
  have hlu : ∀ i, l i < u i := fun i =>
    add_lt_add (mul_lt_mul_of_pos_left (I.lower_lt_upper i) ha)
      (mul_lt_mul_of_pos_left (J.lower_lt_upper i) hb)
  have hsub : (univ.pi fun i => Ioc (l i) (u i)) ⊆ C := by
    intro z hz
    replace hz := mem_univ_pi.mp hz
    let r := fun i => (z i - l i) / (u i - l i)
    have hr : ∀ i, r i ∈ Ioc (0 : ℝ) 1 := fun i =>
      ⟨div_pos (sub_pos.mpr (hz i).1) (sub_pos.mpr (hlu i)),
       (div_le_one (sub_pos.mpr (hlu i))).mpr (sub_le_sub (hz i).2 le_rfl)⟩
    let point := fun (K : Box ι) i => K.lower i + r i * (K.upper i - K.lower i)
    have hpoint : ∀ K : Box ι, point K ∈ K := by
      intro K i
      have hd := sub_pos.mpr (K.lower_lt_upper i)
      refine ⟨lt_add_of_pos_right _ (mul_pos (hr i).1 hd), ?_⟩
      exact (add_le_add le_rfl (mul_le_of_le_one_left hd.le (hr i).2)).trans_eq
        (add_sub_cancel _ _)
    have he : z = a • point I + b • point J := by
      funext i
      have ht : r i * (u i - l i) = z i - l i :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr (hlu i).ne')
      change z i = a * point I i + b * point J i
      dsimp only [point]
      dsimp only [u, l] at ht
      linarith only [ht]
    exact he.symm ▸ h _ (hpoint I) _ (hpoint J)
  refine le_trans ?_ (measureReal_mono hsub hC)
  simp only [measureReal_def, Box.coe_eq_pi, Real.volume_pi_Ioc_toReal I.lower_le_upper,
    Real.volume_pi_Ioc_toReal J.lower_le_upper, Real.volume_pi_Ioc_toReal (fun i => (hlu i).le)]
  have side (K : Box ι) (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
      0 ≤ K.upper i - K.lower i := sub_nonneg.mpr (K.lower_le_upper i)
  rw [← Real.finsetProd_rpow _ _ (side I), ← Real.finsetProd_rpow _ _ (side J),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i hi => ?_) fun i hi => ?_
  · exact mul_nonneg (Real.rpow_nonneg (side I i hi) _) (Real.rpow_nonneg (side J i hi) _)
  · refine (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
      (side I i hi) (side J i hi) hab).trans_eq ?_
    dsimp only [u,l]
    ring

end BrunnMinkowski
