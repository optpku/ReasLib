/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.GCongr
public import ReasLib.Analysis.Convex.StandardSimplex
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ReasLib.LinearAlgebra.AffineIndependent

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

section

variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- A set in a module over a linearly ordered field is convex if and only if it contains every
finite convex combination of its points, with nonnegative weights summing to one. -/
theorem convex_iff_sum_smul_mem {S : Set E} :
    Convex R S ↔
      ∀ (ι : Type u) [Fintype ι] (x : ι → E) (α : ι → R),
        (∀ i, x i ∈ S) →
          (∀ i, 0 ≤ α i) → (∑ i, α i) = 1 → ∑ i, α i • x i ∈ S := by
  constructor
  · intro hS ι _ x α hx hα hsum
    have hmem : (∑ i ∈ (Finset.univ : Finset ι), α i • x i) ∈ S :=
      hS.sum_mem (fun i _ ↦ hα i) (by simpa using hsum) (fun i _ ↦ hx i)
    simpa using hmem
  · intro h
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    let z : ULift.{u} (Fin 2) → E := fun i ↦ ![x, y] i.down
    let α : ULift.{u} (Fin 2) → R := fun i ↦ ![a, b] i.down
    have hz : ∀ i, z i ∈ S := by
      intro i
      rcases i with ⟨i⟩
      fin_cases i <;> simp [z, hx, hy]
    have hα : ∀ i, 0 ≤ α i := by
      intro i
      rcases i with ⟨i⟩
      fin_cases i <;> simp [α, ha, hb]
    have hsum : ∑ i, α i = 1 := by
      calc
        ∑ i, α i = ∑ i : Fin 2, ![a, b] i := by
          simpa [α] using
            (Fintype.sum_equiv Equiv.ulift _ (fun i : Fin 2 ↦ ![a, b] i) (fun _ ↦ rfl))
        _ = 1 := by
          simpa [Fin.sum_univ_two] using hab
    have hmem : ∑ i, α i • z i ∈ S := h (ULift.{u} (Fin 2)) z α hz hα hsum
    have hsum_smul :
        (∑ i, α i • z i) = ∑ i : Fin 2, ![a, b] i • ![x, y] i := by
      simpa [α, z] using
        (Fintype.sum_equiv Equiv.ulift _ (fun i : Fin 2 ↦ ![a, b] i • ![x, y] i)
          (fun _ ↦ rfl))
    rw [hsum_smul] at hmem
    simpa [Fin.sum_univ_two] using hmem

end

section ConvexHull

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Nonnegative real weights with positive total mass are a positive scalar multiple
of a vector in the standard simplex. The scalar can be taken to be the total mass. -/
lemma exists_pos_mul_stdSimplex_of_sum_pos {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hsum : 0 < ∑ i, c i) :
    ∃ lam > 0, ∃ w ∈ stdSimplex ℝ ι, ∀ i, lam * w i = c i := by
  let lam := ∑ i, c i
  have hlam : 0 < lam := hsum
  refine ⟨lam, hlam, fun i => c i / lam, ⟨fun i => div_nonneg (hc i) hlam.le, ?_⟩, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hlam.ne'
  · intro i
    rw [mul_comm, div_mul_cancel₀ _ hlam.ne']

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

/-- A point in the convex hull of an arbitrary union of convex sets can be written as a
convex combination with one representative from each of finitely many distinct members. -/
lemma exists_injective_combination_of_mem_convexHull_iUnion
    {E I : Type*} [AddCommGroup E] [Module ℝ E] (Cᵢ : I → Set E) (hconv : ∀ i, Convex ℝ (Cᵢ i))
    {x : E} (hx : x ∈ convexHull ℝ (⋃ i, Cᵢ i)) :
    ∃ k : Nat, ∃ idx : Fin k → I, ∃ p : Fin k → E, ∃ w : Fin k → Real,
      Function.Injective idx ∧ (∀ j, p j ∈ Cᵢ (idx j)) ∧
        w ∈ stdSimplex ℝ (Fin k) ∧ x = ∑ j, w j • p j := by
  classical
  rcases (mem_convexHull_iff_exists_fintype (R := Real) (s := ⋃ i, Cᵢ i) (x := x)).1 hx with
    ⟨ι, _inst, w0, z, hw0_nonneg, hw0_sum, hz, hsum⟩
  obtain ⟨idx0, hidx0_mem⟩ := Set.exists_index_family_of_mem_iUnion (C := Cᵢ) hz
  let s : Finset I := Finset.image idx0 Finset.univ
  let μ : I → Real := fun b =>
    ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i
  let t : Finset I := s.filter (fun b => μ b ≠ 0)
  let y : I → E := fun b =>
    if μ b = 0 then 0
    else (1 / μ b) • ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i • z i
  have hμ_nonneg : ∀ b, 0 ≤ μ b := by
    intro b
    refine Finset.sum_nonneg ?_
    intro i hi
    exact hw0_nonneg i
  have hy_mem : ∀ b ∈ t, y b ∈ Cᵢ b := by
    intro b hb
    have hμ : μ b ≠ 0 := (Finset.mem_filter.1 hb).2
    have hμ_pos : 0 < μ b := lt_of_le_of_ne (hμ_nonneg b) (Ne.symm hμ)
    let fiber : Finset ι := Finset.univ.filter (fun i => idx0 i = b)
    have hweights_nonneg : ∀ i ∈ fiber, 0 ≤ w0 i / μ b := by
      intro i hi
      exact div_nonneg (hw0_nonneg i) (le_of_lt hμ_pos)
    have hweights_sum : ∑ i ∈ fiber, w0 i / μ b = (1 : Real) := by
      have hμ_ne : μ b ≠ 0 := hμ
      calc
        ∑ i ∈ fiber, w0 i / μ b
            = ∑ i ∈ fiber, w0 i * (μ b)⁻¹ := by
                simp [div_eq_mul_inv]
        _ = (∑ i ∈ fiber, w0 i) * (μ b)⁻¹ := by
                simpa using
                  (Finset.sum_mul (s := fiber) (f := w0) (a := (μ b)⁻¹)).symm
        _ = μ b * (μ b)⁻¹ := by
                simp [μ, fiber]
        _ = 1 := by
                simp [hμ_ne]
    have hz_mem' : ∀ i ∈ fiber, z i ∈ Cᵢ b := by
      intro i hi
      have hidx : idx0 i = b := (Finset.mem_filter.1 hi).2
      simpa [hidx] using hidx0_mem i
    have hy' :
        (∑ i ∈ fiber, (w0 i / μ b) • z i) ∈ Cᵢ b :=
      (hconv b).sum_mem hweights_nonneg hweights_sum hz_mem'
    have hy_eq :
        y b = ∑ i ∈ fiber, (w0 i / μ b) • z i := by
      have hμ_ne : μ b ≠ 0 := hμ
      calc
        y b = (1 / μ b) • ∑ i ∈ fiber, w0 i • z i := by
          simp [y, hμ, fiber]
        _ = ∑ i ∈ fiber, (1 / μ b) • (w0 i • z i) := by
          simpa using (Finset.smul_sum (s := fiber) (f := fun i => w0 i • z i) (r := 1 / μ b))
        _ = ∑ i ∈ fiber, (w0 i / μ b) • z i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [div_eq_mul_inv, smul_smul, mul_comm]
    simpa [hy_eq] using hy'
  have hy_mul :
      ∀ b ∈ s, μ b • y b =
        ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i • z i := by
    intro b hb
    by_cases hμ : μ b = 0
    · have hsum_weights : ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i = 0 := by
        simp [μ, hμ]
      have hzero : ∀ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i = 0 := by
        have hnonneg :
            ∀ i ∈ Finset.univ.filter (fun i => idx0 i = b), 0 ≤ w0 i := by
          intro i hi
          exact hw0_nonneg i
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_weights
      have hsum_zero :
          ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i • z i = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        simp [hzero i hi]
      simp [y, hμ, hsum_zero]
    · have hμ_ne : μ b ≠ 0 := hμ
      have hsum :
          μ b • y b =
            μ b • ((1 / μ b) •
              ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i • z i) := by
        simp [y, hμ]
      calc
        μ b • y b =
            μ b • ((1 / μ b) •
              ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i • z i) := hsum
        _ = (μ b * (1 / μ b)) •
            ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i • z i := by
            simp [smul_smul]
        _ = ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i • z i := by
            simp [div_eq_mul_inv, hμ_ne]
  have hsum_s : ∑ b ∈ s, μ b = ∑ i, w0 i := by
    have hmaps :
        ∀ i ∈ (Finset.univ : Finset ι), idx0 i ∈ s := by
      intro i hi
      exact Finset.mem_image_of_mem idx0 (Finset.mem_univ i)
    simpa [μ] using
      (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι)) (t := s)
        (g := idx0) (f := w0) hmaps)
  have hsum_y : ∑ b ∈ s, μ b • y b = ∑ i, w0 i • z i := by
    have hmaps :
        ∀ i ∈ (Finset.univ : Finset ι), idx0 i ∈ s := by
      intro i hi
      exact Finset.mem_image_of_mem idx0 (Finset.mem_univ i)
    calc
      ∑ b ∈ s, μ b • y b =
          ∑ b ∈ s, ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), w0 i • z i := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            simp [hy_mul b hb]
      _ = ∑ i ∈ (Finset.univ : Finset ι), w0 i • z i := by
            simpa using
              (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι)) (t := s)
                (g := idx0) (f := fun i => w0 i • z i) hmaps)
      _ = ∑ i, w0 i • z i := by simp
  have hx_sum : x = ∑ b ∈ s, μ b • y b := by
    calc
      x = ∑ i, w0 i • z i := by
        simpa using hsum.symm
      _ = ∑ b ∈ s, μ b • y b := by
        symm
        exact hsum_y
  have hx_sum_t : x = ∑ b ∈ t, μ b • y b := by
    have hsum_t_eq :
        ∑ b ∈ t, μ b • y b = ∑ b ∈ s, μ b • y b := by
      have hsum' :
          ∑ b ∈ s.filter (fun b => μ b ≠ 0), μ b • y b = ∑ b ∈ s, μ b • y b := by
        refine (Finset.sum_filter_of_ne (s := s) (p := fun b => μ b ≠ 0)
          (f := fun b => μ b • y b) ?_)
        intro b hb hne
        by_contra hμ
        apply hne
        simp [hμ]
      simpa [t] using hsum'
    calc
      x = ∑ b ∈ s, μ b • y b := hx_sum
      _ = ∑ b ∈ t, μ b • y b := by
        symm
        exact hsum_t_eq
  let k : Nat := t.card
  let e : t ≃ Fin k := t.equivFin
  let idx : Fin k → I := fun j => (e.symm j).1
  let p : Fin k → E := fun j => y (e.symm j).1
  let w : Fin k → Real := fun j => μ (e.symm j).1
  have hidx : Function.Injective idx := by
    intro j1 j2 h
    apply e.symm.injective
    apply Subtype.ext
    simpa [idx] using h
  have hp' : ∀ j, p j ∈ Cᵢ (idx j) := by
    intro j
    have hb : (e.symm j).1 ∈ t := (e.symm j).2
    exact hy_mem _ hb
  have hw' : w ∈ stdSimplex ℝ (Fin k) := by
    refine ⟨?_, ?_⟩
    · intro j
      exact hμ_nonneg _
    · have hsum_t :
          ∑ j, w j = ∑ b : t, μ b.1 := by
        simpa [w] using (Equiv.sum_comp e.symm (fun b : t => μ b.1))
      have hsum_t' : ∑ b : t, μ b.1 = ∑ b ∈ t, μ b := by
        symm
        refine Finset.sum_subtype (s := t) (p := fun b => b ∈ t) (f := μ) ?_
        intro b
        simp
      have hsum_t'' : ∑ b ∈ t, μ b = ∑ b ∈ s, μ b := by
        simpa [t] using (Finset.sum_filter_ne_zero (s := s) (f := μ))
      calc
        ∑ j, w j = ∑ b : t, μ b.1 := hsum_t
        _ = ∑ b ∈ t, μ b := hsum_t'
        _ = ∑ b ∈ s, μ b := hsum_t''
        _ = ∑ i, w0 i := hsum_s
        _ = 1 := hw0_sum
  have hx_eq : x = ∑ j, w j • p j := by
    have hx_subtype : x = ∑ b : t, μ b.1 • y b.1 := by
      have hsum_subtype :
          ∑ b ∈ t, μ b • y b = ∑ b : t, μ b.1 • y b.1 := by
        refine Finset.sum_subtype (s := t) (p := fun b => b ∈ t)
          (f := fun b => μ b • y b) ?_
        intro b
        simp
      calc
        x = ∑ b ∈ t, μ b • y b := hx_sum_t
        _ = ∑ b : t, μ b.1 • y b.1 := hsum_subtype
    have hsum_fin :
        ∑ j, w j • p j = ∑ b : t, μ b.1 • y b.1 := by
      simpa [w, p] using (Equiv.sum_comp e.symm (fun b : t => μ b.1 • y b.1))
    calc
      x = ∑ b : t, μ b.1 • y b.1 := hx_subtype
      _ = ∑ j, w j • p j := by
            symm
            exact hsum_fin
  exact ⟨k, idx, p, w, hidx, hp', hw', hx_eq⟩

end ReasLib.Analysis.Convex

/-- For nonnegative weights `μ` and `ν` on a finite type, with `∑ μ = 1`, there is
an index `j` with `μ j > 0` minimizing `ν i / μ i` among indices with positive `μ i`.
The cross-multiplied inequality `ν j * μ i ≤ ν i * μ j` holds for every index. -/
lemma exists_index_min_ratio_barycentric {ι : Type*} [Fintype ι] {μ ν : ι → Real}
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : (∑ i, μ i) = 1) (hν0 : ∀ i, 0 ≤ ν i) :
    ∃ j : ι, 0 < μ j ∧ ∀ i, ν j * μ i ≤ ν i * μ j := by
  classical
  let s : Finset (ι) := Finset.univ.filter fun i => 0 < μ i
  have hs : s.Nonempty := by
    have hex : ∃ i : ι, μ i ≠ 0 := by
      by_contra h
      push_neg at h
      have : (∑ i : ι, μ i) = 0 := by simp [h]
      simp [hμ1] at this
    rcases hex with ⟨i, hi0⟩
    have hi_pos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm hi0)
    exact ⟨i, by simp [s, hi_pos]⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image s (fun i => ν i / μ i) hs
  refine ⟨j, (Finset.mem_filter.mp hj).2, ?_⟩
  intro i
  by_cases hμi : 0 < μ i
  · have hi : i ∈ s := by simp [s, hμi]
    have hratio : ν j / μ j ≤ ν i / μ i := hjmin i hi
    exact (div_le_div_iff₀ (b := μ j) (d := μ i) (a := ν j) (c := ν i)
      (Finset.mem_filter.mp hj).2 hμi).1 hratio
  · have hμi0 : μ i = 0 := le_antisymm (le_of_not_gt hμi) (hμ0 i)
    have : 0 ≤ ν i * μ j := mul_nonneg (hν0 i) (le_of_lt (Finset.mem_filter.mp hj).2)
    simpa [hμi0] using this

/-- Over a nonempty set `T`, a nonnegative linear combination with `r ≤ m - 1` terms can be
padded with zero coefficients to exactly `m - 1` terms without changing its sum. -/
lemma pad_nonnegLinearCombination_to_fixed_length {n r m : Nat} {T : Set (Fin n → Real)}
    (hT : T.Nonempty) {x : Fin n → Real} (y : Fin r → Fin n → Real) (c : Fin r → Real)
    (hy : ∀ i, y i ∈ T) (hc : ∀ i, 0 ≤ c i) (hx : x = ∑ i, c i • y i) (hr : r ≤ m - 1) :
    ∃ (y' : Fin (m - 1) → Fin n → Real) (c' : Fin (m - 1) → Real),
      (∀ j, y' j ∈ T) ∧ (∀ j, 0 ≤ c' j) ∧ x = ∑ j, c' j • y' j := by
  classical
  rcases hT with ⟨y0, hy0⟩
  let y' : Fin (m - 1) → Fin n → Real :=
    fun j => if h : (j.1 < r) then y ⟨j.1, h⟩ else y0
  let c' : Fin (m - 1) → Real :=
    fun j => if h : (j.1 < r) then c ⟨j.1, h⟩ else 0
  have hy' : ∀ j, y' j ∈ T := by
    intro j
    by_cases h : (j.1 < r)
    · simp [y', h, hy]
    · simp [y', h, hy0]
  have hc' : ∀ j, 0 ≤ c' j := by
    intro j
    by_cases h : (j.1 < r)
    · simp [c', h, hc]
    · simp [c', h]
  have hsum_filter :
      ∑ j, c' j • y' j =
        ∑ j ∈ Finset.univ.filter (fun j => j.1 < r), c' j • y' j := by
    have hsum_if :
        (∑ j, c' j • y' j) = ∑ j, (if j.1 < r then c' j • y' j else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      by_cases h : (j.1 < r)
      · simp [h]
      · simp [h, c', y']
    have hsum_filter' :
        ∑ j ∈ Finset.univ.filter (fun j => j.1 < r), c' j • y' j =
          ∑ j, (if j.1 < r then c' j • y' j else 0) := by
      simpa using
        (Finset.sum_filter (s := (Finset.univ : Finset (Fin (m - 1))))
          (f := fun j => c' j • y' j) (p := fun j => j.1 < r))
    calc
      (∑ j, c' j • y' j) =
          ∑ j, (if j.1 < r then c' j • y' j else 0) := hsum_if
      _ = ∑ j ∈ Finset.univ.filter (fun j => j.1 < r), c' j • y' j := by
          symm
          exact hsum_filter'
  let I : Type := {j : Fin (m - 1) // j.1 < r}
  have hsum_subtype :
      ∑ j ∈ Finset.univ.filter (fun j => j.1 < r), c' j • y' j =
        ∑ j : I, c' j.1 • y' j.1 := by
    refine (Finset.sum_subtype (s := Finset.univ.filter (fun j => j.1 < r))
      (p := fun j => j.1 < r) (f := fun j => c' j • y' j) ?_)
    intro j
    simp
  let e : I ≃ Fin r := by
    classical
    refine
      { toFun := fun j => ⟨j.1.1, j.2⟩
        invFun := fun i => ⟨Fin.castLE hr i, by simp⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro j
      apply Subtype.ext
      ext
      simp
    · intro i
      ext
      simp
  have hsum_I :
      ∑ j : I, c' j.1 • y' j.1 = ∑ i, c i • y i := by
    have hsum_I' :
        ∑ j : I, c' j.1 • y' j.1 = ∑ j : I, c (e j) • y (e j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [c', y', e, j.2]
    have hsum_equiv :
        ∑ j : I, c (e j) • y (e j) = ∑ i, c i • y i := by
      have h := (Equiv.sum_comp (e.symm) (fun j : I => c (e j) • y (e j)))
      simpa using h.symm
    exact hsum_I'.trans hsum_equiv
  have hsum_eq :
      ∑ j, c' j • y' j = ∑ i, c i • y i := by
    calc
      ∑ j, c' j • y' j =
          ∑ j ∈ Finset.univ.filter (fun j => j.1 < r), c' j • y' j := hsum_filter
      _ = ∑ j : I, c' j.1 • y' j.1 := hsum_subtype
      _ = ∑ i, c i • y i := hsum_I
  refine ⟨y', c', hy', hc', ?_⟩
  exact hx.trans hsum_eq.symm

namespace ReasLib.Analysis.Convex

/-- A finite nonnegative weighted sum of points in a union of convex sets can be
represented with no more terms and with each point taken from a distinct labeled set. -/
lemma exists_injective_nonneg_sum_smul
    {k : Nat} {E I : Type*} [AddCommGroup E] [Module ℝ E]
    (Cᵢ : I → Set (E)) (hconv : ∀ i, Convex ℝ (Cᵢ i))
    {x : E} (v : Fin k → E) (c : Fin k → Real)
    (hc : ∀ j, 0 ≤ c j) (hx : x = ∑ j, c j • v j)
    (hmem : ∀ j, ∃ i, v j ∈ Cᵢ i) :
    ∃ m : Nat, m ≤ k ∧
      ∃ (idx : Fin m → I) (v' : Fin m → E) (c' : Fin m → Real),
        Function.Injective idx ∧ (∀ j, v' j ∈ Cᵢ (idx j)) ∧
          (∀ j, 0 ≤ c' j) ∧ x = ∑ j, c' j • v' j := by
  classical
  choose idx0 hidx0_mem using hmem
  let s : Finset I := Finset.image idx0 Finset.univ
  let μ : I → Real := fun b =>
    ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i
  let t : Finset I := s.filter (fun b => μ b ≠ 0)
  let y : I → E := fun b =>
    if μ b = 0 then 0
    else (1 / μ b) • ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i • v i
  have hμ_nonneg : ∀ b, 0 ≤ μ b := by
    intro b
    refine Finset.sum_nonneg ?_
    intro i hi
    exact hc i
  have hy_mem : ∀ b ∈ t, y b ∈ Cᵢ b := by
    intro b hb
    have hμ : μ b ≠ 0 := (Finset.mem_filter.1 hb).2
    have hμ_pos : 0 < μ b := lt_of_le_of_ne (hμ_nonneg b) (Ne.symm hμ)
    let fiber : Finset (Fin k) := Finset.univ.filter (fun i => idx0 i = b)
    have hweights_nonneg : ∀ i ∈ fiber, 0 ≤ c i / μ b := by
      intro i hi
      exact div_nonneg (hc i) (le_of_lt hμ_pos)
    have hweights_sum : ∑ i ∈ fiber, c i / μ b = (1 : Real) := by
      have hμ_ne : μ b ≠ 0 := hμ
      calc
        ∑ i ∈ fiber, c i / μ b
            = ∑ i ∈ fiber, c i * (μ b)⁻¹ := by
                simp [div_eq_mul_inv]
        _ = (∑ i ∈ fiber, c i) * (μ b)⁻¹ := by
                simpa using
                  (Finset.sum_mul (s := fiber) (f := c) (a := (μ b)⁻¹)).symm
        _ = μ b * (μ b)⁻¹ := by
                simp [μ, fiber]
        _ = 1 := by
                simp [hμ_ne]
    have hz_mem' : ∀ i ∈ fiber, v i ∈ Cᵢ b := by
      intro i hi
      have hidx : idx0 i = b := (Finset.mem_filter.1 hi).2
      simpa [hidx] using hidx0_mem i
    have hy' :
        (∑ i ∈ fiber, (c i / μ b) • v i) ∈ Cᵢ b :=
      (hconv b).sum_mem hweights_nonneg hweights_sum hz_mem'
    have hy_eq :
        y b = ∑ i ∈ fiber, (c i / μ b) • v i := by
      have hμ_ne : μ b ≠ 0 := hμ
      calc
        y b = (1 / μ b) • ∑ i ∈ fiber, c i • v i := by
          simp [y, hμ, fiber]
        _ = ∑ i ∈ fiber, (1 / μ b) • (c i • v i) := by
          simpa using (Finset.smul_sum (s := fiber) (f := fun i => c i • v i) (r := 1 / μ b))
        _ = ∑ i ∈ fiber, (c i / μ b) • v i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [div_eq_mul_inv, smul_smul, mul_comm]
    simpa [hy_eq] using hy'
  have hy_mul :
      ∀ b ∈ s, μ b • y b =
        ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i • v i := by
    intro b hb
    by_cases hμ : μ b = 0
    · have hsum_weights :
        ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i = 0 := by
        simp [μ, hμ]
      have hzero :
          ∀ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i = 0 := by
        have hnonneg :
            ∀ i ∈ Finset.univ.filter (fun i => idx0 i = b), 0 ≤ c i := by
          intro i hi
          exact hc i
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_weights
      have hsum_zero :
          ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i • v i = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        simp [hzero i hi]
      simp [y, hμ, hsum_zero]
    · have hμ_ne : μ b ≠ 0 := hμ
      have hsum :
          μ b • y b =
            μ b • ((1 / μ b) •
              ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i • v i) := by
        simp [y, hμ]
      calc
        μ b • y b =
            μ b • ((1 / μ b) •
              ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i • v i) := hsum
        _ = (μ b * (1 / μ b)) •
            ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i • v i := by
            simp [smul_smul]
        _ = ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i • v i := by
            simp [div_eq_mul_inv, hμ_ne]
  have hsum_y : ∑ b ∈ s, μ b • y b = ∑ i, c i • v i := by
    have hmaps :
        ∀ i ∈ (Finset.univ : Finset (Fin k)), idx0 i ∈ s := by
      intro i hi
      exact Finset.mem_image_of_mem idx0 (Finset.mem_univ i)
    calc
      ∑ b ∈ s, μ b • y b =
          ∑ b ∈ s, ∑ i ∈ Finset.univ.filter (fun i => idx0 i = b), c i • v i := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            simp [hy_mul b hb]
      _ = ∑ i ∈ (Finset.univ : Finset (Fin k)), c i • v i := by
            simpa using
              (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k))) (t := s)
                (g := idx0) (f := fun i => c i • v i) hmaps)
      _ = ∑ i, c i • v i := by simp
  have hx_sum : x = ∑ b ∈ s, μ b • y b := by
    calc
      x = ∑ i, c i • v i := hx
      _ = ∑ b ∈ s, μ b • y b := by
        symm
        exact hsum_y
  have hx_sum_t : x = ∑ b ∈ t, μ b • y b := by
    have hsum_t_eq :
        ∑ b ∈ t, μ b • y b = ∑ b ∈ s, μ b • y b := by
      have hsum' :
          ∑ b ∈ s.filter (fun b => μ b ≠ 0), μ b • y b = ∑ b ∈ s, μ b • y b := by
        refine (Finset.sum_filter_of_ne (s := s) (p := fun b => μ b ≠ 0)
          (f := fun b => μ b • y b) ?_)
        intro b hb hne
        by_contra hμ
        apply hne
        simp [hμ]
      simpa [t] using hsum'
    calc
      x = ∑ b ∈ s, μ b • y b := hx_sum
      _ = ∑ b ∈ t, μ b • y b := by
        symm
        exact hsum_t_eq
  let m : Nat := t.card
  let e : t ≃ Fin m := t.equivFin
  let idx : Fin m → I := fun j => (e.symm j).1
  let v' : Fin m → E := fun j => y (e.symm j).1
  let c' : Fin m → Real := fun j => μ (e.symm j).1
  have hidx : Function.Injective idx := by
    intro j1 j2 h
    apply e.symm.injective
    apply Subtype.ext
    simpa [idx] using h
  have hv' : ∀ j, v' j ∈ Cᵢ (idx j) := by
    intro j
    have hb : (e.symm j).1 ∈ t := (e.symm j).2
    exact hy_mem _ hb
  have hc' : ∀ j, 0 ≤ c' j := by
    intro j
    exact hμ_nonneg _
  have hx_eq : x = ∑ j, c' j • v' j := by
    have hx_subtype : x = ∑ b : t, μ b.1 • y b.1 := by
      have hsum_subtype :
          ∑ b ∈ t, μ b • y b = ∑ b : t, μ b.1 • y b.1 := by
        refine Finset.sum_subtype (s := t) (p := fun b => b ∈ t)
          (f := fun b => μ b • y b) ?_
        intro b
        simp
      calc
        x = ∑ b ∈ t, μ b • y b := hx_sum_t
        _ = ∑ b : t, μ b.1 • y b.1 := hsum_subtype
    have hsum_fin :
        ∑ j, c' j • v' j = ∑ b : t, μ b.1 • y b.1 := by
      simpa [c', v'] using (Equiv.sum_comp e.symm (fun b : t => μ b.1 • y b.1))
    calc
      x = ∑ b : t, μ b.1 • y b.1 := hx_subtype
      _ = ∑ j, c' j • v' j := by
            symm
            exact hsum_fin
  have hm_le : m ≤ k := by
    have hs_le : s.card ≤ k := by
      simpa [s] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := idx0))
    have ht_le : t.card ≤ s.card := by
      simpa [t] using (Finset.card_filter_le (s := s) (p := fun b => μ b ≠ 0))
    exact le_trans ht_le hs_le
  exact ⟨m, hm_le, idx, v', c', hidx, hv', hc', hx_eq⟩

/-- For an affinely dependent finite family with nonzero simplex weights, there are
simplex weights representing the same point with a zero coordinate and with no greater
value of the real linear objective determined by `a`. -/
lemma exists_zero_weight_of_not_affineIndependent
    {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {p : ι → E} {w : ι → Real}
    {x : E} (a : ι → Real)
    (hw : w ∈ stdSimplex ℝ ι) (hwnz : ∀ i, w i ≠ 0)
    (hx : x = ∑ i, w i • p i)
    (hdep : ¬ AffineIndependent ℝ p) :
    ∃ (i0 : ι) (w1 : ι → Real),
      w1 ∈ stdSimplex ℝ ι ∧
        x = ∑ i, w1 i • p i ∧
        w1 i0 = 0 ∧
        (∑ i, w1 i * a i ≤ ∑ i, w i * a i) := by
  classical
  rcases hw with ⟨hw_nonneg, hw_sum⟩
  obtain ⟨μ, hsumμ, hsumμp, hμne⟩ :=
    exists_affine_relation_of_not_affineIndependent (p := p) hdep
  let μ' : ι → Real :=
    if 0 ≤ ∑ i, μ i * a i then μ else fun i => -μ i
  have hsumμ' : ∑ i, μ' i = 0 := by
    by_cases hobj : 0 ≤ ∑ i, μ i * a i
    · simp [μ', hobj, hsumμ]
    · simp [μ', hobj, hsumμ, Finset.sum_neg_distrib]
  have hsumμp' : ∑ i, μ' i • p i = 0 := by
    by_cases hobj : 0 ≤ ∑ i, μ i * a i
    · simp [μ', hobj, hsumμp]
    · simp [μ', hobj, Finset.sum_neg_distrib, hsumμp]
  have hμ'ne : ∃ i, μ' i ≠ 0 := by
    by_cases hobj : 0 ≤ ∑ i, μ i * a i
    · simpa [μ', hobj] using hμne
    · simpa [μ', hobj] using hμne
  have hobj' : 0 ≤ ∑ i, μ' i * a i := by
    by_cases hobj : 0 ≤ ∑ i, μ i * a i
    · simp [μ', hobj]
    ·
      have hneg : ∑ i, μ i * a i < 0 := lt_of_not_ge hobj
      have hnonneg : 0 ≤ -∑ i, μ i * a i := by linarith
      have hsum' : ∑ i, μ' i * a i = -∑ i, μ i * a i := by
        calc
          ∑ i, μ' i * a i = ∑ i, (-μ i) * a i := by simp [μ', hobj]
          _ = ∑ i, -(μ i * a i) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            simp [neg_mul]
          _ = -∑ i, μ i * a i := by
            simp [Finset.sum_neg_distrib]
      simpa [hsum'] using hnonneg
  let P : Finset (ι) := Finset.univ.filter (fun i => 0 < μ' i)
  have hPne : P.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
      (s := Finset.univ) μ' hsumμ' (by simpa only [Finset.mem_univ, true_and] using hμ'ne)
    exact ⟨i, by simp [P, hi]⟩
  obtain ⟨i0, hi0P, hmin⟩ := Finset.exists_min_image P (fun i => w i / μ' i) hPne
  have hμi0 : 0 < μ' i0 := (Finset.mem_filter.mp hi0P).2
  have hμi0_ne : μ' i0 ≠ 0 := ne_of_gt hμi0
  let t : Real := w i0 / μ' i0
  let w1 : ι → Real := fun i => w i - t * μ' i
  have ht_nonneg : 0 ≤ t := by
    have hw_pos : 0 < w i0 := lt_of_le_of_ne (hw_nonneg i0) (Ne.symm (hwnz i0))
    exact div_nonneg (le_of_lt hw_pos) (le_of_lt hμi0)
  have hw1_nonneg : ∀ i, 0 ≤ w1 i := by
    intro i
    by_cases hμpos_i : 0 < μ' i
    · have hi : i ∈ P := by simp [P, hμpos_i]
      have hmin_i : t ≤ w i / μ' i := hmin i hi
      have hle : t * μ' i ≤ w i := (le_div_iff₀ hμpos_i).1 hmin_i
      exact sub_nonneg_of_le hle
    · have hμle : μ' i ≤ 0 := le_of_not_gt hμpos_i
      have hterm : 0 ≤ -t * μ' i := by
        have : 0 ≤ t * (-μ' i) := mul_nonneg ht_nonneg (neg_nonneg.mpr hμle)
        simpa [mul_comm, mul_left_comm, mul_assoc, mul_neg, neg_mul] using this
      have : 0 ≤ w i + (-t * μ' i) := add_nonneg (hw_nonneg i) hterm
      simpa [w1, sub_eq_add_neg] using this
  have hw1_sum : ∑ i, w1 i = 1 := by
    have hsum_w1 :
        ∑ i, w1 i = ∑ i, w i - t * ∑ i, μ' i := by
      calc
        ∑ i, w1 i = ∑ i, (w i - t * μ' i) := rfl
        _ = ∑ i, w i - ∑ i, t * μ' i := by
          simp [Finset.sum_sub_distrib]
        _ = ∑ i, w i - t * ∑ i, μ' i := by
          have hsum_mul :
              ∑ i, t * μ' i = t * ∑ i, μ' i := by
            simpa using
              (Finset.mul_sum (s := (Finset.univ : Finset (ι)))
                (f := fun i => μ' i) (a := t)).symm
          simp [hsum_mul]
    calc
      ∑ i, w1 i = ∑ i, w i - t * ∑ i, μ' i := hsum_w1
      _ = 1 := by simp [hw_sum, hsumμ']
  have hw1 : w1 ∈ stdSimplex ℝ ι := ⟨hw1_nonneg, hw1_sum⟩
  have hx1 : x = ∑ i, w1 i • p i := by
    have hsum_p :
        ∑ i, w1 i • p i = ∑ i, w i • p i - t • ∑ i, μ' i • p i := by
      calc
        ∑ i, w1 i • p i = ∑ i, (w i - t * μ' i) • p i := rfl
        _ = ∑ i, w i • p i - ∑ i, (t * μ' i) • p i := by
          simp [sub_smul, Finset.sum_sub_distrib]
        _ = ∑ i, w i • p i - t • ∑ i, μ' i • p i := by
          have hsum_smul :
              ∑ i, (t * μ' i) • p i = t • ∑ i, μ' i • p i := by
            have :
                t • ∑ i, μ' i • p i = ∑ i, t • (μ' i • p i) := by
              simpa using
                (Finset.smul_sum (r := t) (s := (Finset.univ : Finset (ι)))
                  (f := fun i => μ' i • p i))
            have := this.symm
            simpa [mul_smul] using this
          simp [hsum_smul]
    have hsum_p' : ∑ i, w1 i • p i = ∑ i, w i • p i := by
      simpa [hsumμp'] using hsum_p
    exact hx.trans hsum_p'.symm
  have hw1_i0 : w1 i0 = 0 := by
    have hmul : (w i0 / μ' i0) * μ' i0 = w i0 := by
      field_simp [hμi0_ne]
    simp [w1, t, hmul]
  have hobj_le :
      ∑ i, w1 i * a i ≤ ∑ i, w i * a i := by
    have hsum_obj :
        ∑ i, w1 i * a i = ∑ i, w i * a i - t * ∑ i, μ' i * a i := by
      calc
        ∑ i, w1 i * a i = ∑ i, (w i - t * μ' i) * a i := rfl
        _ = ∑ i, (w i * a i - (t * μ' i) * a i) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simpa using (sub_mul (w i) (t * μ' i) (a i))
        _ = ∑ i, w i * a i - ∑ i, (t * μ' i) * a i := by
          simp [Finset.sum_sub_distrib]
        _ = ∑ i, w i * a i - t * ∑ i, μ' i * a i := by
          have hsum_mul :
              ∑ i, (t * μ' i) * a i = t * ∑ i, μ' i * a i := by
            have : ∑ i, t * (μ' i * a i) = t * ∑ i, μ' i * a i := by
              simpa using
                (Finset.mul_sum (s := (Finset.univ : Finset (ι)))
                  (f := fun i => μ' i * a i) (a := t)).symm
            simpa [mul_assoc] using this
          simp [hsum_mul]
    have hnonneg : 0 ≤ t * ∑ i, μ' i * a i := by
      exact mul_nonneg ht_nonneg hobj'
    have := sub_le_self (∑ i, w i * a i) hnonneg
    simpa [hsum_obj] using this
  refine ⟨i0, w1, hw1, hx1, hw1_i0, hobj_le⟩

/-- If a simplex weight vanishes, the nonzero weights can be reindexed by a strictly
smaller finite type, preserving the barycenter and the value of any real linear objective. -/
lemma exists_embedding_drop_zero_weights {E : Type*} [AddCommMonoid E] [Module ℝ E] {k : Nat}
    {p : Fin k → E} {w : Fin k → Real} {x : E} {a : Fin k → Real}
    (hw : w ∈ stdSimplex ℝ (Fin k)) (hx : x = ∑ i, w i • p i)
    (hzero : ∃ i, w i = 0) :
    ∃ (k' : Nat) (e : Fin k' ↪ Fin k) (w' : Fin k' → Real),
      w' ∈ stdSimplex ℝ (Fin k') ∧
        (∀ j, w' j ≠ 0) ∧
        x = ∑ j, w' j • p (e j) ∧
        (∑ j, w' j * a (e j) = ∑ i, w i * a i) ∧
        k' < k := by
  classical
  rcases hw with ⟨hw_nonneg, hw_sum⟩
  let t : Finset (Fin k) := Finset.univ.filter (fun i => w i ≠ 0)
  let k' : Nat := t.card
  let e' : t ≃ Fin k' := t.equivFin
  let e : Fin k' ↪ Fin k :=
    { toFun := fun j => (e'.symm j).1
      inj' := by
        intro j1 j2 h
        apply e'.symm.injective
        apply Subtype.ext
        simpa using h }
  let w' : Fin k' → Real := fun j => w (e j)
  have hwnz' : ∀ j, w' j ≠ 0 := by
    intro j
    have hmem : (e'.symm j).1 ∈ t := (e'.symm j).2
    have hmem' : w (e'.symm j).1 ≠ 0 := (Finset.mem_filter.mp hmem).2
    change w (e'.symm j).1 ≠ 0
    exact hmem'
  have hw'_nonneg : ∀ j, 0 ≤ w' j := by
    intro j
    simpa [w', e] using hw_nonneg (e j)
  have hsum_t :
      t.sum (fun i => w i) = ∑ i, w i := by
    have hsum_filter :=
      (Finset.sum_filter (s := (Finset.univ : Finset (Fin k)))
        (p := fun i => w i ≠ 0) (f := fun i => w i))
    have hsum_if :
        ∑ i, (if w i ≠ 0 then w i else 0) = ∑ i, w i := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      by_cases h : w i = 0 <;> simp [h]
    calc
      t.sum (fun i => w i) =
          ∑ i, (if w i ≠ 0 then w i else 0) := by
        simpa [t] using hsum_filter
      _ = ∑ i, w i := hsum_if
  have hsum_subtype_w :
      t.sum (fun i => w i) = ∑ i : t, w i.1 := by
    refine
      (Finset.sum_subtype (s := t) (p := fun i => i ∈ t) (f := fun i => w i) ?_)
    intro i
    simp
  have hsum_equiv_w :
      ∑ j, w' j = ∑ i : t, w i.1 := by
    change (∑ j : Fin k', w (e'.symm j).1) = _
    exact Equiv.sum_comp e'.symm (fun i : t => w i.1)
  have hsum_w' : ∑ j, w' j = 1 := by
    calc
      ∑ j, w' j = ∑ i : t, w i.1 := hsum_equiv_w
      _ = t.sum (fun i => w i) := by symm; exact hsum_subtype_w
      _ = ∑ i, w i := hsum_t
      _ = 1 := hw_sum
  have hw' : w' ∈ stdSimplex ℝ (Fin k') := ⟨hw'_nonneg, hsum_w'⟩
  have hsum_t_p :
      t.sum (fun i => w i • p i) = ∑ i, w i • p i := by
    have hsum_filter :=
      (Finset.sum_filter (s := (Finset.univ : Finset (Fin k)))
        (p := fun i => w i ≠ 0) (f := fun i => w i • p i))
    have hsum_if :
        ∑ i, (if w i ≠ 0 then w i • p i else 0) = ∑ i, w i • p i := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      by_cases h : w i = 0 <;> simp [h, zero_smul]
    calc
      t.sum (fun i => w i • p i) =
          ∑ i, (if w i ≠ 0 then w i • p i else 0) := by
        simpa [t] using hsum_filter
      _ = ∑ i, w i • p i := hsum_if
  have hsum_subtype_p :
      t.sum (fun i => w i • p i) = ∑ i : t, w i.1 • p i.1 := by
    refine
      (Finset.sum_subtype (s := t) (p := fun i => i ∈ t) (f := fun i => w i • p i) ?_)
    intro i
    simp
  have hsum_equiv_p :
      ∑ j, w' j • p (e j) = ∑ i : t, w i.1 • p i.1 := by
    change (∑ j : Fin k', w (e'.symm j).1 • p (e'.symm j).1) = _
    exact Equiv.sum_comp e'.symm (fun i : t => w i.1 • p i.1)
  have hsum_p :
      ∑ j, w' j • p (e j) = ∑ i, w i • p i := by
    calc
      ∑ j, w' j • p (e j) = ∑ i : t, w i.1 • p i.1 := hsum_equiv_p
      _ = t.sum (fun i => w i • p i) := by symm; exact hsum_subtype_p
      _ = ∑ i, w i • p i := hsum_t_p
  have hx_comb : x = ∑ j, w' j • p (e j) := hx.trans hsum_p.symm
  have hsum_t_a :
      t.sum (fun i => w i * a i) = ∑ i, w i * a i := by
    have hsum_filter :=
      (Finset.sum_filter (s := (Finset.univ : Finset (Fin k)))
        (p := fun i => w i ≠ 0) (f := fun i => w i * a i))
    have hsum_if :
        ∑ i, (if w i ≠ 0 then w i * a i else 0) = ∑ i, w i * a i := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      by_cases h : w i = 0 <;> simp [h]
    calc
      t.sum (fun i => w i * a i) =
          ∑ i, (if w i ≠ 0 then w i * a i else 0) := by
        simpa [t] using hsum_filter
      _ = ∑ i, w i * a i := hsum_if
  have hsum_subtype_a :
      t.sum (fun i => w i * a i) = ∑ i : t, w i.1 * a i.1 := by
    refine
      (Finset.sum_subtype (s := t) (p := fun i => i ∈ t) (f := fun i => w i * a i) ?_)
    intro i
    simp
  have hsum_equiv_a :
      ∑ j, w' j * a (e j) = ∑ i : t, w i.1 * a i.1 := by
    change (∑ j : Fin k', w (e'.symm j).1 * a (e'.symm j).1) = _
    exact Equiv.sum_comp e'.symm (fun i : t => w i.1 * a i.1)
  have hobj_eq :
      ∑ j, w' j * a (e j) = ∑ i, w i * a i := by
    calc
      ∑ j, w' j * a (e j) = ∑ i : t, w i.1 * a i.1 := hsum_equiv_a
      _ = t.sum (fun i => w i * a i) := by symm; exact hsum_subtype_a
      _ = ∑ i, w i * a i := hsum_t_a
  have hsubset : t ⊆ (Finset.univ : Finset (Fin k)) := by
    intro i hi
    simp
  have hne : t ≠ (Finset.univ : Finset (Fin k)) := by
    rcases hzero with ⟨i0, hi0⟩
    intro h_eq
    have : i0 ∈ t := by
      simp [h_eq]
    have hne' : w i0 ≠ 0 := (Finset.mem_filter.mp this).2
    exact hne' hi0
  have hssub : t ⊂ (Finset.univ : Finset (Fin k)) :=
    (Finset.ssubset_iff_subset_ne).2 ⟨hsubset, hne⟩
  have hk' : k' < k := by
    have hk' := Finset.card_lt_card hssub
    simpa [k', t] using hk'
  refine ⟨k', e, w', hw', hwnz', hx_comb, hobj_eq, hk'⟩

end ReasLib.Analysis.Convex
