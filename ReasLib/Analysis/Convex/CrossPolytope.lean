/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GroupWithZero.Action.Pi
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-polytopes and their coordinate lifts

The unit cross-polytope is the `ℓ¹` unit ball, equivalently the intersection
of the halfspaces given by bounding every signed coordinate sum by one.
In positive dimension it is the projection of a lift that writes a vector
as the difference of two nonnegative blocks whose total mass is one.

The module also describes the ball centered at the point with all
coordinates equal to one half and shows that translating it to the
origin gives the unit cross-polytope dilated by half the dimension.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Sections 3.15 and 6.5.
-/

@[expose] public section

open scoped BigOperators

/-- The signed coordinate sum attached to a subset of coordinates. -/
def signed_coordinate_sum {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  S.sum (fun i ↦ x i) - (Finset.univ \ S).sum fun i ↦ x i

/-- The `n`-dimensional octahedron, written in its intrinsic `ℓ¹`-ball form. -/
def octahedron (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∑ i : Fin n, |x i| ≤ 1}

/-- Membership in `octahedron n` is exactly the `ℓ¹` inequality `∑ i |x i| ≤ 1`. -/
theorem mem_octahedron_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ octahedron n ↔ ∑ i : Fin n, |x i| ≤ 1 := by
  rfl

/-- The first `n` lifted coordinates, viewed as the positive block. -/
def octahedron_extension_pos {n : ℕ} (z : Fin (n + n) → ℝ) : Fin n → ℝ :=
  fun i ↦ z (Fin.castAdd n i)

/-- The second `n` lifted coordinates, viewed as the negative block. -/
def octahedron_extension_neg {n : ℕ} (z : Fin (n + n) → ℝ) : Fin n → ℝ :=
  fun i ↦ z (Fin.natAdd n i)

/-- The positive block of a tuple assembled with Fin.addCases is its first input. -/
@[simp] theorem octahedron_extension_pos_addCases {n : ℕ} (u v : Fin n → ℝ) :
    octahedron_extension_pos (Fin.addCases u v) = u := by
  funext i
  simp [octahedron_extension_pos]

/-- The negative block of a tuple assembled with Fin.addCases is its second input. -/
@[simp] theorem octahedron_extension_neg_addCases {n : ℕ} (u v : Fin n → ℝ) :
    octahedron_extension_neg (Fin.addCases u v) = v := by
  funext i
  simpa [Fin.append, octahedron_extension_neg] using (Fin.append_right u v i)

/-- The lifted polyhedron of pairs (x, z) where x is the difference of the two nonnegative
coordinate blocks of z, which together have total mass one. -/
def octahedron_extension (n : ℕ) : Set ((Fin n → ℝ) × (Fin (n + n) → ℝ)) :=
  {xz |
    xz.1 = octahedron_extension_pos xz.2 - octahedron_extension_neg xz.2 ∧
      ((∑ i : Fin n, (octahedron_extension_pos xz.2 i + octahedron_extension_neg xz.2 i)) = 1) ∧
      (∀ i : Fin n, 0 ≤ octahedron_extension_pos xz.2 i) ∧
      ∀ i : Fin n, 0 ≤ octahedron_extension_neg xz.2 i}

/-- Membership in the lift requires that the two blocks be nonnegative, have total mass one,
and have difference x. -/
theorem mem_octahedron_extension_iff
    {n : ℕ} {x : Fin n → ℝ} {z : Fin (n + n) → ℝ} :
    (x, z) ∈ octahedron_extension n ↔
      x = octahedron_extension_pos z - octahedron_extension_neg z ∧
        ((∑ i : Fin n, (octahedron_extension_pos z i + octahedron_extension_neg z i)) = 1) ∧
        (∀ i : Fin n, 0 ≤ octahedron_extension_pos z i) ∧
        ∀ i : Fin n, 0 ≤ octahedron_extension_neg z i := by
  rfl

/-- Any signed subset sum is bounded above by the `ℓ¹` norm. -/
theorem signed_coordinate_sum_le_sum_abs
    {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    signed_coordinate_sum S x ≤ ∑ i : Fin n, |x i| := by
  have hpartition :
      S.sum (fun i ↦ |x i|) + (Finset.univ \ S).sum (fun i ↦ |x i|) =
        ∑ i : Fin n, |x i| := by
    have hdisj : Disjoint S (Finset.univ \ S) := by
      refine Finset.disjoint_left.2 ?_
      intro i hiS hiComp
      exact (Finset.mem_sdiff.mp hiComp).2 hiS
    calc
      S.sum (fun i ↦ |x i|) + (Finset.univ \ S).sum (fun i ↦ |x i|)
          = (S ∪ (Finset.univ \ S)).sum (fun i ↦ |x i|) := by
              symm
              exact Finset.sum_union hdisj
      _ = ∑ i : Fin n, |x i| := by
            rw [Finset.union_sdiff_of_subset (by simp)]
  calc
    signed_coordinate_sum S x
        = S.sum (fun i ↦ x i) + (Finset.univ \ S).sum (fun i ↦ -x i) := by
            rw [signed_coordinate_sum, sub_eq_add_neg, Finset.sum_neg_distrib]
    _ ≤ S.sum (fun i ↦ |x i|) + (Finset.univ \ S).sum (fun i ↦ |x i|) := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_le_sum fun i hi ↦ le_abs_self (x i)
          · exact Finset.sum_le_sum fun i hi ↦ by
              simpa [abs_neg] using neg_le_abs (x i)
    _ = ∑ i : Fin n, |x i| := hpartition

/-- Choosing the nonnegative coordinates as the positive-sign subset turns the signed coordinate
sum into the `ℓ¹` norm. -/
theorem signed_coordinate_sum_filter_nonneg_eq_sum_abs
    {n : ℕ} (x : Fin n → ℝ) :
    signed_coordinate_sum (Finset.univ.filter fun i : Fin n ↦ 0 ≤ x i) x =
      ∑ i : Fin n, |x i| := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 ≤ x i
  have hpos :
      S.sum (fun i ↦ x i) = S.sum (fun i ↦ |x i|) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hxi : 0 ≤ x i := by
      simpa [S] using hi
    simp [abs_of_nonneg hxi]
  have hneg :
      -((Finset.univ \ S).sum fun i ↦ x i) = (Finset.univ \ S).sum fun i ↦ |x i| := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hxi : ¬ 0 ≤ x i := by
      simpa [S] using hi
    have hlt : x i < 0 := lt_of_not_ge hxi
    simp [abs_of_neg hlt]
  have hsplit :
      S.sum (fun i ↦ |x i|) + (Finset.univ \ S).sum (fun i ↦ |x i|) = ∑ i : Fin n, |x i| := by
    rw [show (Finset.univ \ S) = Finset.univ.filter (fun i : Fin n ↦ ¬ 0 ≤ x i) by
      ext i
      simp [S]]
    simpa [S] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n ↦ 0 ≤ x i) (fun i ↦ |x i|))
  calc
    signed_coordinate_sum (Finset.univ.filter fun i : Fin n ↦ 0 ≤ x i) x
        = S.sum (fun i ↦ x i) - (Finset.univ \ S).sum fun i ↦ x i := by
            simp [signed_coordinate_sum, S]
    _ = S.sum (fun i ↦ |x i|) + (Finset.univ \ S).sum fun i ↦ |x i| := by
          rw [sub_eq_add_neg, hpos, hneg]
    _ = ∑ i : Fin n, |x i| := hsplit

/-- The intrinsic `ℓ¹`-ball description of `octahedron n` is equivalent to the signed-facet
description by all signed subset inequalities with right-hand side one. -/
theorem mem_octahedron_iff_forall_signed_coordinate_sum_le_one
    {n : ℕ} {x : Fin n → ℝ} :
    x ∈ octahedron n ↔ ∀ S : Finset (Fin n), signed_coordinate_sum S x ≤ 1 := by
  rw [mem_octahedron_iff]
  constructor
  · intro hx S
    exact (signed_coordinate_sum_le_sum_abs S x).trans hx
  · intro hx
    simpa [signed_coordinate_sum_filter_nonneg_eq_sum_abs x] using
      hx (Finset.univ.filter fun i : Fin n ↦ 0 ≤ x i)

/-- Any point in the lifted formulation lies in the octahedron. -/
theorem mem_octahedron_of_extension
    {n : ℕ} {x : Fin n → ℝ} {z : Fin (n + n) → ℝ}
    (hx : x = octahedron_extension_pos z - octahedron_extension_neg z)
    (hsum : (∑ i : Fin n, (octahedron_extension_pos z i + octahedron_extension_neg z i)) = 1)
    (hz_pos : ∀ i : Fin n, 0 ≤ octahedron_extension_pos z i)
    (hz_neg : ∀ i : Fin n, 0 ≤ octahedron_extension_neg z i) :
    x ∈ octahedron n := by
  rw [mem_octahedron_iff]
  calc
    ∑ i : Fin n, |x i|
        = ∑ i : Fin n, |octahedron_extension_pos z i - octahedron_extension_neg z i| := by
            simp [hx]
    _ ≤ ∑ i : Fin n, (octahedron_extension_pos z i + octahedron_extension_neg z i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact (abs_sub _ _).trans <| by
            rw [abs_of_nonneg (hz_pos i), abs_of_nonneg (hz_neg i)]
    _ = 1 := hsum

/-- The lifted formulation implies every signed facet inequality as a derived consequence. -/
theorem signed_coordinate_sum_le_one_of_extension
    {n : ℕ} {x : Fin n → ℝ} {z : Fin (n + n) → ℝ}
    (hx : x = octahedron_extension_pos z - octahedron_extension_neg z)
    (hsum : (∑ i : Fin n, (octahedron_extension_pos z i + octahedron_extension_neg z i)) = 1)
    (hz_pos : ∀ i : Fin n, 0 ≤ octahedron_extension_pos z i)
    (hz_neg : ∀ i : Fin n, 0 ≤ octahedron_extension_neg z i) :
    ∀ S : Finset (Fin n), signed_coordinate_sum S x ≤ 1 := by
  exact (mem_octahedron_iff_forall_signed_coordinate_sum_le_one.1 <|
    mem_octahedron_of_extension hx hsum hz_pos hz_neg)

/-- An `ℓ¹`-bounded point admits a lifted representation by its positive and negative parts
together with one symmetric slack pair. -/
theorem exists_mem_octahedron_extension_of_sum_abs_le_one
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∑ i : Fin n, |x i| ≤ 1) :
    ∃ z : Fin (n + n) → ℝ, (x, z) ∈ octahedron_extension n := by
  let i0 : Fin n := ⟨0, hn⟩
  let slack : ℝ := (1 - ∑ i : Fin n, |x i|) / 2
  let pos : Fin n → ℝ := fun i ↦ max (x i) 0 + if i = i0 then slack else 0
  let neg : Fin n → ℝ := fun i ↦ max (-x i) 0 + if i = i0 then slack else 0
  let z : Fin (n + n) → ℝ := Fin.addCases pos neg
  have hslack_nonneg : 0 ≤ slack := by
    dsimp [slack]
    linarith
  have hcoord : x = octahedron_extension_pos z - octahedron_extension_neg z := by
    ext i
    simp [z, pos, neg, slack, max_zero_sub_max_neg_zero_eq_self]
  have hsum :
      (∑ i : Fin n, (octahedron_extension_pos z i + octahedron_extension_neg z i)) = 1 := by
    calc
      (∑ i : Fin n, (octahedron_extension_pos z i + octahedron_extension_neg z i))
          = Finset.univ.sum (fun i : Fin n ↦ pos i + neg i) := by
              simp [z]
      _ = (∑ i : Fin n, |x i|) + (slack + slack) := by
            calc
              Finset.univ.sum (fun i : Fin n ↦ pos i + neg i)
                  = Finset.univ.sum fun i : Fin n ↦
                      (max (x i) 0 + max (-x i) 0) +
                        ((if i = i0 then slack else 0) + (if i = i0 then slack else 0)) := by
                          refine Finset.sum_congr rfl ?_
                          intro i hi
                          dsimp [pos, neg]
                          ring
              _ = (∑ i : Fin n, (max (x i) 0 + max (-x i) 0)) +
                    Finset.univ.sum
                      (fun i : Fin n ↦
                        (if i = i0 then slack else 0) + (if i = i0 then slack else 0)) := by
                      rw [Finset.sum_add_distrib]
              _ = (∑ i : Fin n, |x i|) +
                    Finset.univ.sum
                      (fun i : Fin n ↦
                        (if i = i0 then slack else 0) + (if i = i0 then slack else 0)) := by
                      congr 1
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      simp [max_zero_add_max_neg_zero_eq_abs_self]
              _ = (∑ i : Fin n, |x i|) + (slack + slack) := by
                    rw [Finset.sum_add_distrib]
                    simp
      _ = 1 := by
            dsimp [slack]
            linarith
  have hz_pos : ∀ i : Fin n, 0 ≤ octahedron_extension_pos z i := by
    intro i
    by_cases hi : i = i0
    · subst hi
      have hmax : 0 ≤ max (x i0) 0 := le_max_right _ _
      simp [z, pos]
      linarith
    · simp [z, pos, hi]
  have hz_neg : ∀ i : Fin n, 0 ≤ octahedron_extension_neg z i := by
    intro i
    by_cases hi : i = i0
    · subst hi
      have hmax : 0 ≤ max (-x i0) 0 := le_max_right _ _
      simp [z, neg]
      linarith
    · simp [z, neg, hi]
  exact ⟨z, mem_octahedron_extension_iff.2 ⟨hcoord, hsum, hz_pos, hz_neg⟩⟩

/-- In positive dimension, the first-coordinate projection of the two-block lifted polyhedron
is the octahedron. -/
theorem image_fst_octahedron_extension_eq_octahedron {n : ℕ} (hn : 0 < n) :
    Prod.fst '' octahedron_extension n = octahedron n := by
  ext x
  constructor
  · intro hx
    rw [Set.mem_image] at hx
    rcases hx with ⟨xz, hz, hxz⟩
    rcases xz with ⟨x', z⟩
    have hx' : x' = x := by
      simpa using hxz
    subst x'
    rcases mem_octahedron_extension_iff.1 hz with ⟨hxcoord, hsum, hz_pos, hz_neg⟩
    exact mem_octahedron_of_extension hxcoord hsum hz_pos hz_neg
  · intro hx
    have hsum_abs : ∑ i : Fin n, |x i| ≤ 1 := mem_octahedron_iff.1 hx
    rcases exists_mem_octahedron_extension_of_sum_abs_le_one hn hsum_abs with ⟨z, hz⟩
    rw [Set.mem_image]
    exact ⟨(x, z), hz, rfl⟩

namespace CrossPolytope

open scoped Pointwise

noncomputable section

variable {p : ℕ}

/-- The point in dimension `p` with every coordinate equal to `1 / 2`. -/
def halfCenter (p : ℕ) : Fin p → ℝ :=
  fun _ ↦ (1 / 2 : ℝ)

/-- The closed `ℓ¹` ball of radius `p / 2` centered at the point with every coordinate
equal to `1 / 2`. -/
def halfCenteredOctahedron (p : ℕ) : Set (Fin p → ℝ) :=
  {x | ∑ i : Fin p, |x i - halfCenter p i| ≤ (p : ℝ) / 2}

/-- For a nonnegative scalar `a`, a point lies in the `a`-dilate of the unit octahedron
exactly when the sum of its absolute coordinates is at most `a`. -/
lemma mem_smul_octahedron_iff_sum_abs_le
    {a : ℝ} (ha : 0 ≤ a) (r : Fin p → ℝ) :
    r ∈ a • octahedron p ↔ ∑ i : Fin p, |r i| ≤ a := by
  by_cases ha_zero : a = 0
  · have hzero_mem : (0 : Fin p → ℝ) ∈ octahedron p := by
      -- The origin is the center of the canonical octahedron.
      rw [mem_octahedron_iff]
      simp
    have hocta_nonempty : (octahedron p : Set (Fin p → ℝ)).Nonempty := ⟨0, hzero_mem⟩
    rw [ha_zero, Set.zero_smul_set hocta_nonempty]
    change r = 0 ↔ ∑ i : Fin p, |r i| ≤ 0
    constructor
    · intro hr_zero
      -- If the point is forced to be the origin, its `ℓ¹` norm vanishes.
      simp [hr_zero]
    · intro hsum_le
      -- A nonnegative finite sum can be at most `0` only if every summand vanishes.
      have hsum_eq : ∑ i : Fin p, |r i| = 0 := by
        refine le_antisymm hsum_le ?_
        exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (r i)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (r i)] at hsum_eq
      ext i
      have hi_mem : i ∈ Finset.univ := by
        simp
      exact abs_eq_zero.mp (hsum_eq i hi_mem)
  · have ha_pos : 0 < a := by
      exact lt_of_le_of_ne ha fun hzero => ha_zero hzero.symm
    -- For a positive scalar, rewrite set membership by pulling the scalar onto the point.
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha_zero, mem_octahedron_iff]
    have hsum :
        ∑ i : Fin p, |(a⁻¹ • r) i| = a⁻¹ * ∑ i : Fin p, |r i| := by
      calc
        ∑ i : Fin p, |(a⁻¹ • r) i|
            = ∑ i : Fin p, a⁻¹ * |r i| := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [Pi.smul_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr ha)]
        _ = a⁻¹ * ∑ i : Fin p, |r i| := by
              rw [Finset.mul_sum]
    rw [hsum]
    simpa using
      (inv_mul_le_iff₀ ha_pos :
        a⁻¹ * ∑ i : Fin p, |r i| ≤ (1 : ℝ) ↔ ∑ i : Fin p, |r i| ≤ a * 1)

/-- Translating the octahedron centered at the all-half point by the negative of its center
gives the dilation of the unit octahedron by `p / 2`. -/
theorem halfCenteredOctahedron_translate_eq_smul
    (p : ℕ) :
    {r : Fin p → ℝ | halfCenter p + r ∈ halfCenteredOctahedron p} =
      ((p : ℝ) / 2) • octahedron p := by
  ext r
  have hhalf_nonneg : 0 ≤ ((p : ℝ) / 2) := by
    positivity
  -- Translating by the center removes the offset and leaves the `ℓ¹` ball of radius `p / 2`.
  rw [mem_smul_octahedron_iff_sum_abs_le (p := p) (a := (p : ℝ) / 2) hhalf_nonneg r]
  simp [halfCenteredOctahedron, halfCenter]

end

end CrossPolytope
