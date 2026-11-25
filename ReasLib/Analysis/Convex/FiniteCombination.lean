module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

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
  have hw_mem : (w : Fin l → ℝ) ∈ stdSimplex ℝ (Fin l) := ⟨hw_nonneg, hw_sum⟩
  have hxL : L w = x := by
    simpa [L] using hx.symm
  have hL_basis : L ∘ (fun i : Fin l ↦ Pi.single i 1) = a := by
    funext i
    simp [L]
  rw [← hxL]
  rw [← convexHull_rangle_single_eq_stdSimplex (R := ℝ) (ι := Fin l)] at hw_mem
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
  simp only [Set.mem_setOf_eq]

end ConvexHull

end ReasLib.Analysis.Convex

/-- A finite simplex-weighted sum with strictly positive weights lies in the interior of the
convex hull of its vertices whenever that interior is nonempty. -/
theorem stdSimplex.sum_smul_mem_interior_convexHull_of_pos
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
    {l : ℕ} {a : Fin l → E} {w : Fin l → ℝ}
    (hΩ : (interior (convexHull ℝ (Set.range a))).Nonempty)
    (hw : w ∈ stdSimplex ℝ (Fin l))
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
  have hΩ_image : Ω = L '' stdSimplex ℝ (Fin l) := by
    rw [← convexHull_rangle_single_eq_stdSimplex (ℝ) (Fin l),
      LinearMap.image_convexHull, ← Set.range_comp, hL_basis]
  obtain ⟨y, hyΩ⟩ := hΩ
  have hy_mem : y ∈ Ω := interior_subset hyΩ
  obtain ⟨u, hu, rfl⟩ : ∃ u, u ∈ stdSimplex ℝ (Fin l) ∧ L u = y := by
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
