/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

import ReasLib.Data.Set.Union
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Finite convex combinations

Finite combinations with nonnegative weights summing to one characterize
convexity and membership in a convex hull. Strictly positive weights give an
interior point of the hull of the vertices when that hull has nonempty
interior. For a union of convex sets, repeated contributions from a single
member of the family can be combined into one representative.

The module also gives bounds for perturbing simplex weights and a support
reduction step for an affinely dependent family. That step preserves the
barycenter while removing a positive weight without increasing a prescribed
linear objective on the weights.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 6, 10, and 17.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 1.
-/

@[expose] public section

open scoped BigOperators

universe u

section ConvexHull

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {l : ℕ} {a : Fin l → E}

/-- A finite weighted sum with nonnegative weights summing to one belongs to the convex hull
of its vertex family. -/
lemma weighted_sum_mem_convexHull_range
    (w : Fin l → ℝ) {x : E}
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1)
    (hx : x = ∑ i, w i • a i) :
    x ∈ convexHull ℝ (Set.range a) := by
  -- View the weighted sum as the image of a point of the standard simplex under the linear map
  -- sending basis vectors to the vertices `a i`.
  let L : (Fin l → ℝ) →ₗ[ℝ] E :=
    ∑ i, (LinearMap.proj (R := ℝ) i).smulRight (a i)
  have hw_mem : (w : Fin l → ℝ) ∈ standardSimplex ℝ (Fin l) := ⟨hw_nonneg, hw_sum⟩
  have hxL : L w = x := by
    simpa [L] using hx.symm
  have hL_basis : L ∘ (fun i : Fin l ↦ Pi.single i 1) = a := by
    funext i
    simp [L]
  rw [← hxL]
  rw [← convexHull_range_single_eq_standardSimplex (R := ℝ) (ι := Fin l)] at hw_mem
  rw [← hL_basis, Set.range_comp, ← LinearMap.image_convexHull]
  exact ⟨w, hw_mem, rfl⟩

end ConvexHull

namespace ReasLib.Analysis.Convex

section ConvexHull

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A point in a real convex hull admits a finite representation by points of the set with
nonnegative coefficients summing to one, and conversely. -/
theorem mem_convexHull_iff_exists_fin {S : Set E} {x : E} :
    x ∈ convexHull ℝ S ↔
      ∃ m : ℕ,
        ∃ s : Fin m → E,
          ∃ w : Fin m → ℝ,
            (∀ i, s i ∈ S) ∧
              (∀ i, 0 ≤ w i) ∧
              (∑ i, w i = 1) ∧
              (∑ i, w i • s i = x) := by
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨ι, _, w, s, hw, hsum, hs, hx⟩
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun j ↦ s (e.symm j), fun j ↦ w (e.symm j), ?_⟩
    refine ⟨fun j ↦ hs (e.symm j), fun j ↦ hw (e.symm j), ?_, ?_⟩
    · simpa [e] using
        ((Fintype.sum_equiv e w (fun j ↦ w (e.symm j)) (fun i ↦ by simp [e])).symm.trans hsum)
    · simpa [e] using
        ((Fintype.sum_equiv e (fun i ↦ w i • s i)
          (fun j ↦ w (e.symm j) • s (e.symm j)) (fun i ↦ by simp [e])).symm.trans hx)
  · rintro ⟨m, s, w, hs, hw, hsum, hx⟩
    exact ⟨Fin m, inferInstance, w, s, hw, hsum, hs, hx⟩

/-- A point lies in the convex hull of a set in a real vector space exactly when it is a finite
center of mass of points of the set with nonnegative weights summing to one. -/
theorem mem_convexHull_iff_exists_centerMass (C : Set E) (x : E) :
    x ∈ convexHull ℝ C ↔
      ∃ ι : Type, ∃ t : Finset ι, ∃ w : ι → ℝ, ∃ z : ι → E,
        (∀ i ∈ t, 0 ≤ w i) ∧
          ∑ i ∈ t, w i = 1 ∧
          (∀ i ∈ t, z i ∈ C) ∧
          t.centerMass w z = x := by
  rw [_root_.convexHull_eq]
  simp only [Set.mem_ofPred_eq]

end ConvexHull

end ReasLib.Analysis.Convex

/-- A finite simplex-weighted sum with strictly positive weights lies in the interior of the
convex hull of its vertices whenever that interior is nonempty. -/
theorem stdSimplex.sum_smul_mem_interior_convexHull_of_pos
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
    {l : ℕ} {a : Fin l → E} {w : Fin l → ℝ}
    (hΩ : (interior (convexHull ℝ (Set.range a))).Nonempty)
    (hw : w ∈ standardSimplex ℝ (Fin l))
    (hwPos : ∀ j, 0 < w j) :
    (∑ j, w j • a j) ∈ interior (convexHull ℝ (Set.range a)) := by
  classical
  let Ω : Set (E) := convexHull ℝ (Set.range a)
  change (interior Ω).Nonempty at hΩ
  change (∑ j, w j • a j) ∈ interior Ω
  have hl : (Finset.univ : Finset (Fin l)).Nonempty := by
    by_contra hl
    have hempty : (Finset.univ : Finset (Fin l)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hl
    have hsum := hw.2
    rw [hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  let L : (Fin l → ℝ) →ₗ[ℝ] (E) :=
    ∑ i, (LinearMap.proj (R := ℝ) i).smulRight (a i)
  have hL_basis : L ∘ (fun i : Fin l ↦ Pi.single i 1) = a := by
    funext i
    simp [L]
  have hΩ_image : Ω = L '' standardSimplex ℝ (Fin l) := by
    rw [← convexHull_range_single_eq_standardSimplex (ℝ) (Fin l),
      LinearMap.image_convexHull, ← Set.range_comp, hL_basis]
  obtain ⟨y, hyΩ⟩ := hΩ
  have hy_mem : y ∈ Ω := interior_subset hyΩ
  obtain ⟨u, hu, rfl⟩ : ∃ u, u ∈ standardSimplex ℝ (Fin l) ∧ L u = y := by
    rw [hΩ_image] at hy_mem
    simpa only [Set.mem_image] using hy_mem
  let m : ℝ := Finset.univ.inf' hl w
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hl).2 fun j _ ↦ hwPos j
  have hm_le (j : Fin l) : m ≤ w j := Finset.inf'_le _ (Finset.mem_univ j)
  let ε : ℝ := min (m / 2) (1 / 2)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min (half_pos hm_pos) (by norm_num)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_le_w (j : Fin l) : ε ≤ w j := by
    exact (min_le_left _ _).trans ((half_le_self hm_pos.le).trans (hm_le j))
  have hu_le_one (j : Fin l) : u j ≤ 1 := by
    rw [← hu.2]
    exact Finset.single_le_sum (fun k _ ↦ hu.1 k) (Finset.mem_univ j)
  let ρ : Fin l → ℝ := fun j ↦ w j - ε * u j
  have hρ_nonneg (j : Fin l) : 0 ≤ ρ j := by
    dsimp [ρ]
    exact sub_nonneg.mpr <| (mul_le_of_le_one_right hε_pos.le (hu_le_one j)).trans (hε_le_w j)
  have hρ_sum : ∑ j, ρ j = 1 - ε := by
    rw [show (∑ j, ρ j) = ∑ j, w j - ε * ∑ j, u j by
      simp [ρ, Finset.sum_sub_distrib, Finset.mul_sum]]
    rw [hw.2, hu.2, mul_one]
  let w' : Fin l → ℝ := fun j ↦ ρ j / (1 - ε)
  let z : E := ∑ j, w' j • a j
  have hden_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
  have hw'_nonneg (j : Fin l) : 0 ≤ w' j := div_nonneg (hρ_nonneg j) hden_pos.le
  have hw'_sum : ∑ j, w' j = 1 := by
    calc
      ∑ j, w' j = (∑ j, ρ j) / (1 - ε) := by simp [w', Finset.sum_div]
      _ = 1 := by rw [hρ_sum]; exact div_self hden_pos.ne'
  have hzΩ : z ∈ Ω :=
    weighted_sum_mem_convexHull_range (a := a) w' hw'_nonneg hw'_sum rfl
  have hLu : L u = ∑ j, u j • a j := by
    simp [L]
  have hsplit :
      ∑ j, w j • a j = (1 - ε) • z + ε • L u := by
    rw [hLu]
    simp only [z, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hrescale : (1 - ε) * w' j = ρ j := by
      dsimp [w']
      field_simp [hden_pos.ne']
    rw [hrescale]
    dsimp [ρ]
    module
  rw [hsplit]
  exact (convex_convexHull ℝ (Set.range a)).combo_self_interior_mem_interior
    hzΩ hyΩ hden_pos.le hε_pos (by ring)


section CenterMass

universe uι uR uU

variable {ι : Type uι}
variable {R : Type uR} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A convex set contains the center of mass of a finite family of its points when the weights
are nonnegative and sum to one. -/
theorem Convex.centerMass_mem_of_sum_eq_one
    {U : Type uU} [Fintype ι] [AddCommGroup U] [Module R U]
    {S : Set U} (hS : Convex R S) (u : ι → U) (hu : ∀ i, u i ∈ S)
    (α : ι → R) (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) :
    (Finset.univ).centerMass α u ∈ S := by
  classical
  exact hS.centerMass_mem
    (fun i _ ↦ hα_nonneg i)
    (by simpa only [hα_sum] using (zero_lt_one : (0 : R) < 1))
    (fun i _ ↦ hu i)

end CenterMass

/-- If a finite convex combination of real values bounded above by `c` equals `c`,
then every term with nonzero weight equals `c`. -/
lemma eq_of_weighted_sum_eq_of_nonneg_of_le
    {ι : Type*}
    (t : Finset ι)
    (w f : ι → ℝ)
    (c : ℝ)
    (hw₀ : ∀ i ∈ t, 0 ≤ w i)
    (hw₁ : ∑ i ∈ t, w i = 1)
    (hf : ∀ i ∈ t, f i ≤ c)
    (hsum : ∑ i ∈ t, w i * f i = c) :
    ∀ i ∈ t, w i ≠ 0 → f i = c := by
  intro i hi hwi
  -- The nonnegative deficits `w i * (c - f i)` sum to zero, so each one vanishes.
  have hsum_zero : ∑ j ∈ t, w j * (c - f j) = 0 := by
    calc
      ∑ j ∈ t, w j * (c - f j)
          = ∑ j ∈ t, (w j * c - w j * f j) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
      _ = (∑ j ∈ t, w j * c) - ∑ j ∈ t, w j * f j := by
            rw [Finset.sum_sub_distrib]
      _ = c - c := by
            rw [← Finset.sum_mul, hw₁, one_mul, hsum]
      _ = 0 := by ring
  have hterm_zero :
      ∀ j ∈ t, w j * (c - f j) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hsum_zero
    intro j hj
    exact mul_nonneg (hw₀ j hj) (sub_nonneg.mpr (hf j hj))
  have hfactor_zero : c - f i = 0 := by
    rcases mul_eq_zero.mp (hterm_zero i hi) with hwi_zero | hfactor_zero
    · exact False.elim (hwi hwi_zero)
    · exact hfactor_zero
  linarith

/-- If a nonnegative weighted average of terms bounded above by `β`
already equals `β`, then every positive-weight term is itself equal to `β`. -/
lemma Fintype.eq_of_weighted_sum_eq_of_nonneg_of_le
    {ι : Type*} [Fintype ι] (w a : ι → ℝ) {β : ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (ha_le : ∀ i, a i ≤ β)
    (hw_sum : ∑ i, w i = 1)
    (havg : ∑ i, w i * a i = β) :
    ∀ i, w i ≠ 0 → a i = β := by
  intro i hwi
  exact _root_.eq_of_weighted_sum_eq_of_nonneg_of_le Finset.univ w a β
    (fun j _ ↦ hw_nonneg j) hw_sum (fun j _ ↦ ha_le j) havg i (Finset.mem_univ i) hwi

/-- A center of mass with nonnegative weights summing to one and nonzero weights only on
two endpoints lies on their segment. -/
lemma Finset.centerMass_mem_segment_of_nonzero_weight
    {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : Finset ι) (w : ι → ℝ) (z : ι → E) {x y : E}
    (hw_nonneg : ∀ i ∈ t, 0 ≤ w i)
    (hw_sum : ∑ i ∈ t, w i = 1)
    (hz : ∀ i ∈ t, w i ≠ 0 → z i = x ∨ z i = y) :
    t.centerMass w z ∈ segment ℝ x y := by
  classical
  -- Filter away zero-weight terms so the remaining support lands in the two-point set `{x,y}`.
  rw [← Finset.centerMass_filter_ne_zero (t := t) (w := w) (z := z)]
  rw [← convexHull_pair]
  refine Finset.centerMass_mem_convexHull (t := {i ∈ t | w i ≠ 0}) ?_ ?_ ?_
  · intro i hi
    exact hw_nonneg i (Finset.mem_filter.mp hi).1
  · -- The filtered support still has total weight `1`, hence positive total mass.
    have hw_sum_filter : ∑ i ∈ {i ∈ t | w i ≠ 0}, w i = 1 := by
      rw [Finset.sum_filter_ne_zero]
      exact hw_sum
    simp [hw_sum_filter]
  · intro i hi
    rcases hz i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 with rfl | rfl <;> simp

/-- A point belongs to the convex hull of a finite indexed family exactly
when it has nonnegative barycentric coordinates summing to `1`. -/
lemma mem_convexHull_range_iff_exists_barycentric_weights_fintype
    {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] {v : ι → E} {x : E} :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ lam : ι → ℝ, (∀ i : ι, 0 ≤ lam i) ∧
        (∑ i, lam i = 1) ∧ x = ∑ i, lam i • v i := by
  classical
  constructor
  · intro hx
    -- Convert the finite-support affine-combination witness into full `ι` barycentric
    -- coordinates by extending the weights with `0` off the support.
    rw [convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w, hw_nonneg, hw_sum, hx⟩
    let lam : ι → ℝ := Set.indicator (↑s) w
    have hlam_nonneg : 0 ≤ lam := by
      intro j
      by_cases hj : j ∈ s
      · simp [lam, hj, hw_nonneg j hj]
      · simp [lam, hj]
    have hlam_sum : ∑ i : ι, lam i = 1 := by
      have hsum' : ∑ i : ι, lam i = s.sum w := by
        simpa [lam] using
          (Finset.sum_indicator_subset w (by simp : s ⊆ Finset.univ))
      rw [hsum']
      exact hw_sum
    have hx' : ∑ i : ι, lam i • v i = x := by
      have hsub : s ⊆ Finset.univ := by
        intro i hi
        simp
      have hs :
          s.affineCombination ℝ v w =
            Finset.univ.affineCombination ℝ v lam := by
        simpa [lam] using
          (Finset.affineCombination_indicator_subset
            (k := ℝ) (w := w) (p := v) hsub)
      calc
        ∑ i : ι, lam i • v i = Finset.univ.affineCombination ℝ v lam := by
          symm
          exact Finset.affineCombination_eq_linear_combination Finset.univ v lam hlam_sum
        _ = s.affineCombination ℝ v w := hs.symm
        _ = x := hx
    exact ⟨lam, fun i ↦ hlam_nonneg i, hlam_sum, hx'.symm⟩
  · rintro ⟨lam, hlam_nonneg, hlam_sum, hlamx⟩
    -- Package the full-index barycentric coordinates directly as a convex-hull witness.
    exact
      mem_convexHull_of_exists_fintype lam v hlam_nonneg hlam_sum
        (fun i ↦ Set.mem_range_self i) (by simpa using hlamx.symm)

namespace ReasLib.Analysis.Convex

/-- A norm bound for the change in a weighted sum when a nonnegative increment `δ`
is added to each weight and all weights are divided by `1 + (m + 1) * δ`. -/
lemma norm_weightedSum_perturb_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : Nat)
    (w : Fin (Nat.succ m) → Real)
    (x_i : Fin (Nat.succ m) → E)
    {δ : Real} (hδ : 0 ≤ δ) :
    let c : Real := 1 + (Nat.succ m : Real) * δ
    let w' : Fin (Nat.succ m) → Real := fun i => (w i + δ) / c
    ‖Finset.univ.sum (fun i => w' i • x_i i) -
        Finset.univ.sum (fun i => w i • x_i i)‖ ≤
      (δ / c) *
        (‖Finset.univ.sum (fun i => x_i i)‖ +
          (Nat.succ m : Real) * ‖Finset.univ.sum (fun i => w i • x_i i)‖) := by
  classical
  intro c w'
  have hcpos : 0 < c := by
    have hm : 0 ≤ (Nat.succ m : Real) := by exact_mod_cast (Nat.zero_le _)
    have hnonneg : 0 ≤ (Nat.succ m : Real) * δ := mul_nonneg hm hδ
    linarith
  have hsum :
      Finset.univ.sum (fun i => w' i • x_i i) =
        (c⁻¹) • Finset.univ.sum (fun i => w i • x_i i) +
          (δ * c⁻¹) • Finset.univ.sum (fun i => x_i i) := by
    have hterm :
        ∀ i, w' i • x_i i = (w i * c⁻¹) • x_i i + (δ * c⁻¹) • x_i i := by
      intro i
      calc
        w' i • x_i i = ((w i + δ) * c⁻¹) • x_i i := by
          simp [w', div_eq_mul_inv]
        _ = (w i * c⁻¹ + δ * c⁻¹) • x_i i := by
          simp [add_mul]
        _ = (w i * c⁻¹) • x_i i + (δ * c⁻¹) • x_i i := by
          simpa using (add_smul (w i * c⁻¹) (δ * c⁻¹) (x_i i))
    calc
      Finset.univ.sum (fun i => w' i • x_i i) =
          Finset.univ.sum (fun i => (w i * c⁻¹) • x_i i + (δ * c⁻¹) • x_i i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [hterm i]
      _ = Finset.univ.sum (fun i => (w i * c⁻¹) • x_i i) +
            Finset.univ.sum (fun i => (δ * c⁻¹) • x_i i) := by
        simp [Finset.sum_add_distrib]
      _ = (c⁻¹) • Finset.univ.sum (fun i => w i • x_i i) +
            (δ * c⁻¹) • Finset.univ.sum (fun i => x_i i) := by
        have hsum_w :
            Finset.univ.sum (fun i => (w i * c⁻¹) • x_i i) =
              (c⁻¹) • Finset.univ.sum (fun i => w i • x_i i) := by
          have :
              (fun i => (w i * c⁻¹) • x_i i) =
                (fun i => (c⁻¹) • (w i • x_i i)) := by
            funext i
            simp [smul_smul, mul_comm]
          simp [this, Finset.smul_sum]
        have hsum_x :
            Finset.univ.sum (fun i => (δ * c⁻¹) • x_i i) =
              (δ * c⁻¹) • Finset.univ.sum (fun i => x_i i) := by
          simp [Finset.smul_sum]
        simp [hsum_w, hsum_x]
  have hdiff :
      Finset.univ.sum (fun i => w' i • x_i i) -
          Finset.univ.sum (fun i => w i • x_i i) =
        (δ * c⁻¹) •
          (Finset.univ.sum (fun i => x_i i) -
            (Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)) := by
    have hcoeff : (c⁻¹ - 1) = -((Nat.succ m : Real) * (δ * c⁻¹)) := by
      have : c - 1 = (Nat.succ m : Real) * δ := by
        simp [c, add_comm, mul_comm]
      have h1 : (c⁻¹ - 1) = (1 - c) / c := by
        field_simp [hcpos.ne']
      calc
        (c⁻¹ - 1) = (1 - c) / c := h1
        _ = -((c - 1) / c) := by ring
        _ = -((Nat.succ m : Real) * δ / c) := by simp [this]
        _ = -((Nat.succ m : Real) * (δ * c⁻¹)) := by
          simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    have hsub :
        (c⁻¹) • Finset.univ.sum (fun i => w i • x_i i) +
            -Finset.univ.sum (fun i => w i • x_i i) =
          (c⁻¹ - 1) • Finset.univ.sum (fun i => w i • x_i i) := by
      calc
        (c⁻¹) • Finset.univ.sum (fun i => w i • x_i i) +
            -Finset.univ.sum (fun i => w i • x_i i) =
          (c⁻¹) • Finset.univ.sum (fun i => w i • x_i i) +
            (-1 : Real) • Finset.univ.sum (fun i => w i • x_i i) := by
          simp
        _ = (c⁻¹ + -1) • Finset.univ.sum (fun i => w i • x_i i) := by
          simpa [add_comm, add_left_comm, add_assoc] using
            (add_smul (c⁻¹) (-1) (Finset.univ.sum (fun i => w i • x_i i))).symm
        _ = (c⁻¹ - 1) • Finset.univ.sum (fun i => w i • x_i i) := by
          simp [sub_eq_add_neg]
    calc
      Finset.univ.sum (fun i => w' i • x_i i) -
          Finset.univ.sum (fun i => w i • x_i i) =
          (c⁻¹) • Finset.univ.sum (fun i => w i • x_i i) +
            (δ * c⁻¹) • Finset.univ.sum (fun i => x_i i) -
            Finset.univ.sum (fun i => w i • x_i i) := by
        simp [hsum]
      _ = (c⁻¹) • Finset.univ.sum (fun i => w i • x_i i) +
            -Finset.univ.sum (fun i => w i • x_i i) +
            (δ * c⁻¹) • Finset.univ.sum (fun i => x_i i) := by
        abel
      _ = (c⁻¹ - 1) • Finset.univ.sum (fun i => w i • x_i i) +
            (δ * c⁻¹) • Finset.univ.sum (fun i => x_i i) := by
        simp [hsub]
      _ = (δ * c⁻¹) •
            (Finset.univ.sum (fun i => x_i i) -
              (Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)) := by
        simp [hcoeff, sub_eq_add_neg, add_comm, smul_add, smul_smul, mul_comm]
  have hnorm :
      ‖Finset.univ.sum (fun i => w' i • x_i i) -
          Finset.univ.sum (fun i => w i • x_i i)‖ ≤
        (δ * c⁻¹) *
          (‖Finset.univ.sum (fun i => x_i i)‖ +
            (Nat.succ m : Real) * ‖Finset.univ.sum (fun i => w i • x_i i)‖) := by
    have hnonneg : 0 ≤ δ * c⁻¹ := by
      have hcpos' : 0 < c := hcpos
      exact mul_nonneg hδ (le_of_lt (inv_pos.mpr hcpos'))
    calc
      ‖Finset.univ.sum (fun i => w' i • x_i i) -
          Finset.univ.sum (fun i => w i • x_i i)‖ =
          ‖(δ * c⁻¹) •
              (Finset.univ.sum (fun i => x_i i) -
                (Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i))‖ := by
        simp [hdiff]
      _ = (δ * c⁻¹) *
            ‖Finset.univ.sum (fun i => x_i i) -
              (Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)‖ := by
        have habs : ‖(δ * c⁻¹)‖ = δ * c⁻¹ := by
          simpa [Real.norm_eq_abs] using (abs_of_nonneg hnonneg)
        calc
          ‖(δ * c⁻¹) •
              (Finset.univ.sum (fun i => x_i i) -
                (Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i))‖ =
              ‖(δ * c⁻¹)‖ *
                ‖Finset.univ.sum (fun i => x_i i) -
                  (Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)‖ := by
            simpa using
              (norm_smul (δ * c⁻¹)
                (Finset.univ.sum (fun i => x_i i) -
                  (Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)))
          _ = (δ * c⁻¹) *
                ‖Finset.univ.sum (fun i => x_i i) -
                  (Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)‖ := by
            simp [habs]
      _ ≤ (δ * c⁻¹) *
            (‖Finset.univ.sum (fun i => x_i i)‖ +
              ‖(Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)‖) := by
        gcongr
        simpa using
          (norm_sub_le (Finset.univ.sum (fun i => x_i i))
            ((Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)))
      _ = (δ * c⁻¹) *
            (‖Finset.univ.sum (fun i => x_i i)‖ +
              (Nat.succ m : Real) * ‖Finset.univ.sum (fun i => w i • x_i i)‖) := by
        have hnorm_smul :
            ‖(Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)‖ =
              (Nat.succ m : Real) * ‖Finset.univ.sum (fun i => w i • x_i i)‖ := by
          have hnonneg' : 0 ≤ (Nat.succ m : Real) := by
            exact_mod_cast (Nat.zero_le _)
          have hnorm' : ‖(Nat.succ m : Real)‖ = (Nat.succ m : Real) := by
            simpa [Real.norm_eq_abs] using (abs_of_nonneg hnonneg')
          calc
            ‖(Nat.succ m : Real) • Finset.univ.sum (fun i => w i • x_i i)‖ =
                ‖(Nat.succ m : Real)‖ * ‖Finset.univ.sum (fun i => w i • x_i i)‖ := by
              simpa using
                (norm_smul (Nat.succ m : Real) (Finset.univ.sum (fun i => w i • x_i i)))
            _ = (Nat.succ m : Real) * ‖Finset.univ.sum (fun i => w i • x_i i)‖ := by
              rw [hnorm']
        rw [hnorm_smul]
  have hswap' : (δ * c⁻¹) = δ / c := by
    simp [div_eq_mul_inv]
  simpa [hswap'] using hnorm

/-- A point in the convex hull of a finite union of nonempty convex sets is a convex
combination with one point from each set, including sets assigned weight zero. -/
lemma exists_weights_points_of_mem_convexHull_iUnion {E : Type*} [AddCommGroup E]
    [Module ℝ E] (m : Nat)
    (C : Fin (Nat.succ m) → Set (E))
    (hCne : ∀ i, (C i).Nonempty) (hCconv : ∀ i, Convex Real (C i)) :
    ∀ x ∈ convexHull Real (⋃ i, C i),
      ∃ (w : Fin (Nat.succ m) → Real) (x_i : Fin (Nat.succ m) → E),
        (∀ i, 0 ≤ w i) ∧ (Finset.univ.sum (fun i => w i) = 1) ∧
          (∀ i, x_i i ∈ C i) ∧ x = Finset.univ.sum (fun i => w i • x_i i) := by
  classical
  intro x hx
  rcases (mem_convexHull_iff_exists_fintype (R := Real)
      (s := ⋃ i, C i) (x := x)).1 hx with
    ⟨ι, _hfin, w, y, hw0, hw1, hyUnion, hxsum⟩
  obtain ⟨f, hyC⟩ := Set.exists_index_family_of_mem_iUnion (C := C) (x := y) hyUnion
  choose x0 hx0 using hCne
  let t : Fin (Nat.succ m) → Finset ι :=
    fun j => (Finset.univ : Finset ι).filter (fun i => f i = j)
  let wsum : Fin (Nat.succ m) → Real := fun j => Finset.sum (t j) (fun i => w i)
  let x_i : Fin (Nat.succ m) → E :=
    fun j =>
      if wsum j = 0 then x0 j
      else (1 / wsum j) • (Finset.sum (t j) (fun i => w i • y i))
  have hw_nonneg : ∀ j, 0 ≤ wsum j := by
    intro j
    exact Finset.sum_nonneg (by intro i hi; exact hw0 i)
  have hx_i_mem : ∀ j, x_i j ∈ C j := by
    intro j
    by_cases hzero : wsum j = 0
    · simp [x_i, hzero, hx0]
    · have hpos : 0 < wsum j := by
        exact lt_of_le_of_ne (hw_nonneg j) (Ne.symm hzero)
      have hweights_nonneg :
          ∀ i ∈ t j, 0 ≤ (w i / wsum j) := by
        intro i hi
        exact div_nonneg (hw0 i) (le_of_lt hpos)
      have hweights_sum :
          Finset.sum (t j) (fun i => w i / wsum j) = 1 := by
        have hsum :
            Finset.sum (t j) (fun i => w i / wsum j) =
              (1 / wsum j) * Finset.sum (t j) (fun i => w i) := by
          calc
            Finset.sum (t j) (fun i => w i / wsum j) =
                Finset.sum (t j) (fun i => w i * (wsum j)⁻¹) := by
              simp [div_eq_mul_inv]
            _ = (Finset.sum (t j) (fun i => w i)) * (wsum j)⁻¹ := by
              simpa using
                (Finset.sum_mul (s := t j) (f := fun i => w i) (a := (wsum j)⁻¹)).symm
            _ = (1 / wsum j) * Finset.sum (t j) (fun i => w i) := by
              simp [div_eq_mul_inv, mul_comm]
        have hsum' : Finset.sum (t j) (fun i => w i) = wsum j := by
          simp [wsum]
        calc
          Finset.sum (t j) (fun i => w i / wsum j) =
              (1 / wsum j) * Finset.sum (t j) (fun i => w i) := hsum
          _ = (1 / wsum j) * wsum j := by simp [hsum']
          _ = 1 := by
            field_simp [hzero]
      have hy_mem : ∀ i ∈ t j, y i ∈ C j := by
        intro i hi
        have hf : f i = j := (Finset.mem_filter.1 hi).2
        simpa [hf] using hyC i
      have hsum_mem :
          (Finset.sum (t j) (fun i => (w i / wsum j) • y i)) ∈ C j :=
        (hCconv j).sum_mem hweights_nonneg hweights_sum hy_mem
      have hx_i_eq :
          x_i j = Finset.sum (t j) (fun i => (w i / wsum j) • y i) := by
        have :
            (1 / wsum j) • (Finset.sum (t j) (fun i => w i • y i)) =
              Finset.sum (t j) (fun i => (w i / wsum j) • y i) := by
          simp [div_eq_mul_inv, Finset.smul_sum, smul_smul, mul_comm]
        simpa [x_i, hzero] using this
      simpa [hx_i_eq] using hsum_mem
  have hsum_weights : Finset.univ.sum (fun j => wsum j) = 1 := by
    have hsum' :
        Finset.univ.sum (fun j => wsum j) =
          Finset.univ.sum (fun i : ι => w i) := by
      simpa [wsum, t] using
        (Finset.sum_fiberwise (s := (Finset.univ : Finset ι))
          (g := f) (f := fun i => w i))
    simpa [hsum'] using hw1
  have hterm :
      ∀ j, wsum j • x_i j = Finset.sum (t j) (fun i => w i • y i) := by
    intro j
    by_cases hzero : wsum j = 0
    · have hsum0 : Finset.sum (t j) (fun i => w i) = 0 := by
        simpa [wsum] using hzero
      have hzero_i : ∀ i ∈ t j, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (s := t j) (f := w)
            (fun i hi => hw0 i)).1 hsum0
      have hsum0' : Finset.sum (t j) (fun i => w i • y i) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        simp [hzero_i i hi]
      simp [x_i, hzero, hsum0']
    · have hwsum : wsum j ≠ 0 := hzero
      calc
        wsum j • x_i j =
            wsum j • ((1 / wsum j) • Finset.sum (t j) (fun i => w i • y i)) := by
          simp [x_i, hzero]
        _ = (wsum j * (1 / wsum j)) •
              Finset.sum (t j) (fun i => w i • y i) := by
          simp [smul_smul]
        _ = (1 : Real) • Finset.sum (t j) (fun i => w i • y i) := by
          field_simp [hwsum]
        _ = Finset.sum (t j) (fun i => w i • y i) := by
          simp
  have hxsum' :
      x = Finset.univ.sum (fun j => wsum j • x_i j) := by
    have hsumfiber :
        Finset.univ.sum (fun j => Finset.sum (t j) (fun i => w i • y i)) =
          Finset.univ.sum (fun i : ι => w i • y i) := by
      simpa [t] using
        (Finset.sum_fiberwise (s := (Finset.univ : Finset ι))
          (g := f) (f := fun i => w i • y i))
    calc
      x = Finset.univ.sum (fun i : ι => w i • y i) := by
        simpa using hxsum.symm
      _ = Finset.univ.sum (fun j => Finset.sum (t j) (fun i => w i • y i)) := by
        symm
        exact hsumfiber
      _ = Finset.univ.sum (fun j => wsum j • x_i j) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        symm
        exact hterm j
  refine ⟨wsum, x_i, hw_nonneg, hsum_weights, hx_i_mem, hxsum'⟩

end ReasLib.Analysis.Convex
