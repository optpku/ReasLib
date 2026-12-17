/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Volume.Cut

/-!
# Multiplicative Brunn–Minkowski on finite grids

Induct on the total number of coordinate tests. A test on one set determines
a quantile of the other. The two corresponding pairs of pieces land on
opposite sides of a hyperplane in the target.
-/

public section

noncomputable section

open Set MeasureTheory BoxIntegral
open scoped ENNReal Topology

namespace BrunnMinkowski

variable {ι : Type*} [Fintype ι]

variable {s r t : Finset (ι × ℝ)} {A B C : Set (ι → ℝ)} {a b : ℝ}

private def Bound (a b : ℝ) (A B : Set (ι → ℝ)) : Prop :=
  ∀ C : Set (ι → ℝ), volume C ≠ ⊤ → (∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) →
    volume.real A ^ a * volume.real B ^ b ≤ volume.real C

private theorem Bound.symm (h : Bound a b A B) : Bound b a B A := by
  intro C hC hm
  rw [mul_comm]
  exact h C hC fun x hx y hy => by rw [add_comm]; exact hm y hy x hx

private theorem prop_mul {p X Y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ha : 0 < a) (hab : a + b = 1) :
    (p * X) ^ a * (p * Y) ^ b = p * (X ^ a * Y ^ b) := by
  rw [Real.mul_rpow hp hx, Real.mul_rpow hp hy, mul_mul_mul_comm]
  by_cases h : p = 0
  · subst p
    rw [Real.zero_rpow ha.ne', zero_mul, zero_mul]
  · rw [← Real.rpow_add (lt_of_le_of_ne hp (Ne.symm h)), hab, Real.rpow_one]

private theorem cut_step (g : Grid s A) (g' : Grid t B) (hA : volume A ≠ ⊤)
    (hB : volume B ≠ ⊤) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (i : ι) (c : ℝ) (hsr : ∀ p ∈ s, p = (i,c) ∨ p ∈ r)
    (ih : ∀ {X Y : Set (ι → ℝ)}, Grid r X → Grid t Y →
      volume X ≠ ⊤ → volume Y ≠ ⊤ → Bound a b X Y) : Bound a b A B := by
  intro C hC hm
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := A)) with h | h
  · rw [← h, Real.zero_rpow ha.ne', zero_mul]
    exact measureReal_nonneg
  let p := volume.real (A ∩ {x | x i ≤ c}) / volume.real A
  have hp : 0 ≤ p := div_nonneg measureReal_nonneg h.le
  have hp' : p ≤ 1 := (div_le_one h).mpr (measureReal_mono inter_subset_left hA)
  have e : volume.real (A ∩ {x | x i ≤ c}) = p * volume.real A :=
    (div_mul_cancel₀ _ h.ne').symm
  obtain ⟨d, e'⟩ := g'.cut_mass hB i
    (show p * volume.real B ∈ Icc (0 : ℝ) (volume.real B) from
      ⟨mul_nonneg hp measureReal_nonneg, mul_le_of_le_one_left measureReal_nonneg hp'⟩)
  have u : volume.real (A ∩ {x | c < x i}) = (1 - p) * volume.real A := by
    linarith only [e, split_mass hA i c]
  have u' : volume.real (B ∩ {x | d < x i}) = (1 - p) * volume.real B := by
    linarith only [e', split_mass hB i d]
  obtain ⟨gl, gu⟩ := g.cut i c hsr
  obtain ⟨gl', gu'⟩ := g'.cut i d (t := t) (fun _ ht => .inr ht)
  have hleft := ih gl gl' (measure_ne_top_of_subset inter_subset_left hA)
    (measure_ne_top_of_subset inter_subset_left hB)
    (C ∩ {z | z i ≤ a * c + b * d}) (measure_ne_top_of_subset inter_subset_left hC)
    fun x hx y hy => ⟨hm x hx.1 y hy.1, add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le)
      (mul_le_mul_of_nonneg_left hy.2 hb.le)⟩
  have hright := ih gu gu' (measure_ne_top_of_subset inter_subset_left hA)
    (measure_ne_top_of_subset inter_subset_left hB)
    (C ∩ {z | a * c + b * d < z i}) (measure_ne_top_of_subset inter_subset_left hC)
    fun x hx y hy => ⟨hm x hx.1 y hy.1, add_lt_add (mul_lt_mul_of_pos_left hx.2 ha)
      (mul_lt_mul_of_pos_left hy.2 hb)⟩
  rw [e, e', prop_mul hp measureReal_nonneg measureReal_nonneg ha hab] at hleft
  rw [u, u', prop_mul (sub_nonneg.mpr hp') measureReal_nonneg measureReal_nonneg ha hab] at hright
  have hsum := add_le_add hleft hright
  rw [split_mass hC, ← add_mul, add_sub_cancel, one_mul] at hsum
  exact hsum

private theorem induction_bound (k : ℕ) (hsize : s.card + t.card ≤ k)
    (g : Grid s A) (g' : Grid t B) (hA : volume A ≠ ⊤)
    (hB : volume B ≠ ⊤) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) : Bound a b A B := by
  classical
  induction k using Nat.strong_induction_on generalizing s t A B a b with
  | h k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨⟨i,c⟩, hmem⟩
    · rcases t.eq_empty_or_nonempty with rfl | ⟨⟨i,c⟩, hmem⟩
      · intro C hC hm
        rcases A.eq_empty_or_nonempty with rfl | hne
        · simp [Real.zero_rpow ha.ne', measureReal_nonneg]
        rcases B.eq_empty_or_nonempty with rfl | hne'
        · simp [Real.zero_rpow hb.ne', measureReal_nonneg]
        obtain ⟨I, rfl⟩ := g.box_of_nonempty hne
        obtain ⟨J, rfl⟩ := g'.box_of_nonempty hne'
        exact box_bound I J ha hb hab hC hm
      · apply Bound.symm
        apply cut_step g' g hB hA hb ha ((add_comm _ _).trans hab) i c
          (r := t.erase (i,c)) (fun p hp => or_iff_not_imp_left.mpr fun h => Finset.mem_erase.mpr ⟨h,hp⟩)
        intro X Y gx gy hx hy
        exact ih _ (by have := Finset.card_erase_lt_of_mem hmem; omega) le_rfl gx gy hx hy
          hb ha ((add_comm _ _).trans hab)
    · apply cut_step g g' hA hB ha hb hab i c (r := s.erase (i,c))
        (fun p hp => or_iff_not_imp_left.mpr fun h => Finset.mem_erase.mpr ⟨h,hp⟩)
      intro X Y gx gy hx hy
      exact ih _ (by have := Finset.card_erase_lt_of_mem hmem; omega) le_rfl gx gy hx hy ha hb hab

/-- Multiplicative Brunn–Minkowski for grid sets. -/
theorem grid_bound (g : Grid s A) (g' : Grid t B) (hA : volume A ≠ ⊤)
    (hB : volume B ≠ ⊤) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hC : volume C ≠ ⊤) (hm : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    volume.real A ^ a * volume.real B ^ b ≤ volume.real C :=
  induction_bound _ le_rfl g g' hA hB ha hb hab C hC hm

end BrunnMinkowski
