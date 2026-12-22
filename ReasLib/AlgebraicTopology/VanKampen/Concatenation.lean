/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.VanKampen.CutpointDecomposition

/-!
# Subdivisions of concatenated paths

Rescale the subdivisions of two composable paths to the two halves of the
unit interval. Splitting the resulting subdivision at the midpoint identifies
its morphism with the composite of the two original morphisms. For paths in
one cover member, the same identity follows from functoriality there.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits
open Path.Homotopic.Quotient
open TopologicalSpace.Opens
open unitInterval
open scoped FundamentalGroupoid

noncomputable section

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

/-- On the left half of the unit interval, the concatenated path
evaluates exactly like the corresponding rescaled subpath of `γ`. -/
theorem trans_subpath_left_apply_eq
    {x y z : X} (γ : Path x y) (δ : Path y z)
    (a b : I)
    (ha : (a : ℝ) ≤ 1 / 2)
    (hb : (b : ℝ) ≤ 1 / 2)
    (s : I) :
    (γ.trans δ).subpath a b s =
      γ.subpath
        ⟨2 * a, (mul_pos_mem_iff zero_lt_two).2 ⟨a.2.1, ha⟩⟩
        ⟨2 * b, (mul_pos_mem_iff zero_lt_two).2 ⟨b.2.1, hb⟩⟩ s := by
  -- On the left half, `Path.trans_apply` always evaluates through `γ`, so the two formulas agree
  -- pointwise after rescaling.
  have hs : ((1 - (s : ℝ)) * a + (s : ℝ) * b : ℝ) ≤ 1 / 2 := by
    nlinarith [ha, hb, s.2.1, s.2.2]
  have hs' : ((1 - (s : ℝ)) * a + (s : ℝ) * b : ℝ) ≤ (2⁻¹ : ℝ) := by
    simpa using hs
  have hcombo :
      (⟨2 * ((1 - (s : ℝ)) * a + (s : ℝ) * b),
          (mul_pos_mem_iff zero_lt_two).2 ⟨by
            nlinarith [a.2.1, b.2.1, s.2.1, s.2.2], hs⟩⟩ : I) =
        Set.Icc.convexComb
          ⟨2 * a, (mul_pos_mem_iff zero_lt_two).2 ⟨a.2.1, ha⟩⟩
          ⟨2 * b, (mul_pos_mem_iff zero_lt_two).2 ⟨b.2.1, hb⟩⟩
          s := by
    ext
    simp [Set.Icc.coe_convexComb]
    ring
  simpa [Path.subpath, hs', hcombo] using
    (Path.trans_apply γ δ (Set.Icc.convexComb a b s))

/-- The midpoint of `γ.trans δ` is the common endpoint of `γ` and `δ`.
-/
theorem trans_midpoint_eq
    {x y z : X} (γ : Path x y) (δ : Path y z) :
    (γ.trans δ) (⟨(1 : ℝ) / 2, by norm_num⟩ : I) = y := by
  -- At the midpoint the left branch of `Path.trans_apply` is selected, so the value is `γ 1`.
  simp [Path.trans_apply]

/-- On the right half of the unit interval, the concatenated path
evaluates like the corresponding rescaled subpath of `δ`, with the midpoint case normalized to the
common endpoint. -/
theorem trans_subpath_right_apply_eq_or_midpoint
    {x y z : X} (γ : Path x y) (δ : Path y z)
    (a b : I)
    (ha : (1 / 2 : ℝ) ≤ a)
    (hb : (1 / 2 : ℝ) ≤ b)
    (s : I) :
    (γ.trans δ).subpath a b s =
      δ.subpath
        ⟨2 * a - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ha, a.2.2⟩⟩
        ⟨2 * b - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨hb, b.2.2⟩⟩ s := by
  let c : I := Set.Icc.convexComb a b s
  let a' : I := ⟨2 * a - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ha, a.2.2⟩⟩
  let b' : I := ⟨2 * b - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨hb, b.2.2⟩⟩
  have hc_lower : (1 / 2 : ℝ) ≤ c := by
    -- Convex combinations of right-half points stay on the right half as well.
    change (1 / 2 : ℝ) ≤ ((1 - (s : ℝ)) * a + (s : ℝ) * b)
    nlinarith [ha, hb, s.2.1, s.2.2]
  have hcombo :
      (⟨2 * c - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨hc_lower, c.2.2⟩⟩ : I) =
        Set.Icc.convexComb a' b' s := by
    -- Rescaling `[1 / 2, 1]` back to `[0, 1]` commutes with the affine interpolation defining the
    -- subpath.
    ext
    simp [Set.Icc.coe_convexComb, a', b', c]
    ring
  by_cases hc : (c : ℝ) ≤ 1 / 2
  · have hc_eq_real : (c : ℝ) = 1 / 2 := by
      linarith
    have hmid : (γ.trans δ) c = y := by
      -- If the interpolated point lands exactly at the midpoint, the two path pieces agree there.
      have hc_eq : c = (⟨(1 : ℝ) / 2, by norm_num⟩ : I) := by
        ext
        simpa using hc_eq_real
      rw [hc_eq]
      simpa using trans_midpoint_eq γ δ
    have hparam_zero :
        (⟨2 * c - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨hc_lower, c.2.2⟩⟩ : I) = 0 := by
      -- The right-half rescaling sends the midpoint to `0`.
      ext
      change 2 * (c : ℝ) - 1 = 0
      nlinarith [hc_eq_real]
    calc
      (γ.trans δ).subpath a b s = (γ.trans δ) c := by
        rfl
      _ = y := hmid
      _ = δ 0 := by
        simp
      _ = δ (⟨2 * c - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨hc_lower, c.2.2⟩⟩ : I) := by
        rw [hparam_zero]
      _ = δ (Set.Icc.convexComb a' b' s) := by
        rw [hcombo]
      _ = δ.subpath a' b' s := by
        rfl
  · have hc' : ¬ (c : ℝ) ≤ (2⁻¹ : ℝ) := by
      simpa using hc
    have htrans :
        (γ.trans δ) c =
          δ (⟨2 * c - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨hc_lower, c.2.2⟩⟩ : I) := by
      -- Away from the midpoint, `Path.trans_apply` is already on the `δ` branch.
      rw [Path.trans_apply]
      simp [hc']
    calc
      (γ.trans δ).subpath a b s = (γ.trans δ) c := by
        rfl
      _ = δ (⟨2 * c - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨hc_lower, c.2.2⟩⟩ : I) := htrans
      _ = δ (Set.Icc.convexComb a' b' s) := by
        rw [hcombo]
      _ = δ.subpath a' b' s := by
        rfl

/-- A left-half subpath of `γ.trans δ` has exactly the same image as
the corresponding rescaled subpath of `γ`. -/
theorem trans_subpath_left_range_eq
    {x y z : X} (γ : Path x y) (δ : Path y z)
    (a b : I)
    (ha : (a : ℝ) ≤ 1 / 2)
    (hb : (b : ℝ) ≤ 1 / 2) :
    Set.range ((γ.trans δ).subpath a b) =
      Set.range
        (γ.subpath
          ⟨2 * a, (mul_pos_mem_iff zero_lt_two).2 ⟨a.2.1, ha⟩⟩
          ⟨2 * b, (mul_pos_mem_iff zero_lt_two).2 ⟨b.2.1, hb⟩⟩) := by
  -- Compare the two ranges pointwise using the already-proved left-half evaluation formula.
  ext p
  constructor
  · intro hp
    rcases hp with ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    simpa using (trans_subpath_left_apply_eq γ δ a b ha hb s).symm
  · intro hp
    rcases hp with ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    simpa using trans_subpath_left_apply_eq γ δ a b ha hb s

/-- Any cover-subordinate left-half segment of `γ` yields the
corresponding cover-subordinate left-half segment of `γ.trans δ`. -/
theorem trans_subpath_left_range_subset
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y z : X} (γ : Path x y) (δ : Path y z)
    (a b : I)
    (ha : (a : ℝ) ≤ 1 / 2)
    (hb : (b : ℝ) ≤ 1 / 2)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hsub :
      Set.range
          (γ.subpath
            ⟨2 * a, (mul_pos_mem_iff zero_lt_two).2 ⟨a.2.1, ha⟩⟩
            ⟨2 * b, (mul_pos_mem_iff zero_lt_two).2 ⟨b.2.1, hb⟩⟩) ⊆
        O i) :
    Set.range ((γ.trans δ).subpath a b) ⊆ O i := by
  -- Rewrite the concatenated left-half segment to the rescaled `γ`-segment and reuse `hsub`.
  rw [trans_subpath_left_range_eq γ δ a b ha hb]
  exact hsub

/-- A right-half subpath of `γ.trans δ` has exactly the same image as
the corresponding rescaled subpath of `δ`. -/
theorem trans_subpath_right_range_eq
    {x y z : X} (γ : Path x y) (δ : Path y z)
    (a b : I)
    (ha : (1 / 2 : ℝ) ≤ a)
    (hb : (1 / 2 : ℝ) ≤ b) :
    Set.range ((γ.trans δ).subpath a b) =
      Set.range
        (δ.subpath
          ⟨2 * a - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ha, a.2.2⟩⟩
          ⟨2 * b - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨hb, b.2.2⟩⟩) := by
  -- The same pointwise comparison works on the right half after the affine reparameterization of
  -- `δ`.
  ext p
  constructor
  · intro hp
    rcases hp with ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    simpa using (trans_subpath_right_apply_eq_or_midpoint γ δ a b ha hb s).symm
  · intro hp
    rcases hp with ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    simpa using trans_subpath_right_apply_eq_or_midpoint γ δ a b ha hb s

/-- Any cover-subordinate right-half segment of `δ` yields the
corresponding cover-subordinate right-half segment of `γ.trans δ`. -/
theorem trans_subpath_right_range_subset
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y z : X} (γ : Path x y) (δ : Path y z)
    (a b : I)
    (ha : (1 / 2 : ℝ) ≤ a)
    (hb : (1 / 2 : ℝ) ≤ b)
    {i : TopologicalSpace.IsOpenCover.Index O}
    (hsub :
      Set.range
          (δ.subpath
            ⟨2 * a - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ha, a.2.2⟩⟩
            ⟨2 * b - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨hb, b.2.2⟩⟩) ⊆
        O i) :
    Set.range ((γ.trans δ).subpath a b) ⊆ O i := by
  -- Rewrite the concatenated right-half segment to the rescaled `δ`-segment and reuse `hsub`.
  rw [trans_subpath_right_range_eq γ δ a b ha hb]
  exact hsub

/-- Halving a point of the unit interval stays inside the unit interval.
-/
theorem midpoint_left_half_mem (a : I) : 0 ≤ (a : ℝ) / 2 ∧ (a : ℝ) / 2 ≤ 1 := by
  constructor <;> nlinarith [a.2.1, a.2.2]

/-- Rescaling a point of `I` to the left half `[0, 1 / 2]`. -/
noncomputable def midpoint_left_half (a : I) : I :=
  ⟨(a : ℝ) / 2, midpoint_left_half_mem a⟩

/-- Shifting a point of the unit interval to the right half
`[1 / 2, 1]`. -/
theorem midpoint_right_half_mem (a : I) :
    0 ≤ ((a : ℝ) + 1) / 2 ∧ ((a : ℝ) + 1) / 2 ≤ 1 := by
  constructor <;> nlinarith [a.2.1, a.2.2]

/-- Rescaling a point of `I` to the right half `[1 / 2, 1]`. -/
noncomputable def midpoint_right_half (a : I) : I :=
  ⟨((a : ℝ) + 1) / 2, midpoint_right_half_mem a⟩

/-- When a glued breakpoint lies on the right half, subtracting the
left-length recovers the corresponding right-hand breakpoint index. -/
private theorem midpoint_glued_right_point_index_lt
    {n m : ℕ}
    (k : Fin (n + m + 1))
    (hk : ¬ k.1 < n) :
    k.1 - n < m + 1 := by
  have hklt : k.1 < n + m + 1 := k.is_lt
  omega

/-- The right-half point index used by the midpoint-glued subdivision.
-/
private noncomputable def midpoint_glued_right_point_index
    {n m : ℕ}
    (k : Fin (n + m + 1))
    (hk : ¬ k.1 < n) :
    Fin (m + 1) :=
  ⟨k.1 - n, midpoint_glued_right_point_index_lt k hk⟩

/-- When a glued interval lies on the right half, subtracting the
left-length recovers the corresponding right-hand label index. -/
private theorem midpoint_glued_right_label_index_lt
    {n m : ℕ}
    (k : Fin (n + m))
    (hk : ¬ k.1 < n) :
    k.1 - n < m := by
  have hklt : k.1 < n + m := k.is_lt
  omega

/-- The right-half label index used by the midpoint-glued subdivision.
-/
private noncomputable def midpoint_glued_right_label_index
    {n m : ℕ}
    (k : Fin (n + m))
    (hk : ¬ k.1 < n) :
    Fin m :=
  ⟨k.1 - n, midpoint_glued_right_label_index_lt k hk⟩

/-- The explicit breakpoint tuple obtained by gluing the subdivision of
`γ` to the subdivision of `δ` at the midpoint. -/
noncomputable def midpoint_glued_points
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (t' : Fin (m + 1) → I) :
    Fin (n + m + 1) → I := fun k ↦
  if hk : k.1 < n then
    midpoint_left_half (t ⟨k.1, Nat.lt_succ_of_lt hk⟩)
  else
    midpoint_right_half (t' ⟨k.1 - n, by have hklt := k.is_lt; omega⟩)

/-- The explicit cover-label family on the midpoint-glued subdivision.
-/
noncomputable def midpoint_glued_labels
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {n m : ℕ}
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (u' : Fin m → TopologicalSpace.IsOpenCover.Index O) :
    Fin (n + m) → TopologicalSpace.IsOpenCover.Index O := fun k ↦
  if hk : k.1 < n then
    u ⟨k.1, hk⟩
  else
    u' ⟨k.1 - n, by have hklt := k.is_lt; omega⟩

/-- The midpoint-glued breakpoint tuple starts at `0`. -/
theorem midpoint_glued_points_zero
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (t' : Fin (m + 1) → I)
    (hn : n ≠ 0)
    (ht0 : t 0 = 0) :
    midpoint_glued_points t t' 0 = 0 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  ext
  simp [midpoint_glued_points,  midpoint_left_half, ht0, hpos]

/-- The midpoint-glued breakpoint tuple ends at `1`. -/
theorem midpoint_glued_points_last
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (t' : Fin (m + 1) → I)
    (ht'1 : t' (Fin.last m) = 1) :
    midpoint_glued_points t t' (Fin.last (n + m)) = 1 := by
  have hnot : ¬ (Fin.last (n + m)).1 < n := by
    simp [Fin.last]
  have hlast :
      midpoint_glued_right_point_index (Fin.last (n + m)) hnot = Fin.last m := by
    ext
    simp [midpoint_glued_right_point_index, Fin.last]
  rw [show midpoint_glued_points t t' (Fin.last (n + m)) =
      midpoint_right_half (t' (midpoint_glued_right_point_index (Fin.last (n + m)) hnot)) by
      simp [midpoint_glued_points, midpoint_glued_right_point_index]]
  rw [hlast, ht'1]
  ext
  simp [midpoint_right_half]

/-- The midpoint-glued breakpoint tuple remains monotone. -/
theorem midpoint_glued_points_monotone
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (t' : Fin (m + 1) → I)
    (htmono : Monotone t)
    (ht'mono : Monotone t') :
    Monotone (midpoint_glued_points t t') := by
  intro a b hab
  change (((midpoint_glued_points t t' a : I) : ℝ)) ≤
      (((midpoint_glued_points t t' b : I) : ℝ))
  by_cases ha : a.1 < n
  · by_cases hb : b.1 < n
    · let ia : Fin (n + 1) := ⟨a.1, Nat.lt_succ_of_lt ha⟩
      let ib : Fin (n + 1) := ⟨b.1, Nat.lt_succ_of_lt hb⟩
      have hit : t ia ≤ t ib := by
        exact htmono (by simpa [ia, ib] using hab)
      have hscaled : (((t ia : I) : ℝ) / 2) ≤ (((t ib : I) : ℝ) / 2) := by
        exact div_le_div_of_nonneg_right hit (by positivity)
      simpa [midpoint_glued_points, midpoint_glued_right_point_index, ha, hb, midpoint_left_half, ia, ib] using hscaled
    · have hleft : (((midpoint_glued_points t t' a : I) : ℝ)) ≤ 1 / 2 := by
        let ia : Fin (n + 1) := ⟨a.1, Nat.lt_succ_of_lt ha⟩
        have hscaled : (((t ia : I) : ℝ) / 2) ≤ 1 / 2 := by
          nlinarith [(t ia).2.2]
        simpa [midpoint_glued_points, midpoint_glued_right_point_index, ha, midpoint_left_half, ia] using hscaled
      have hright : (1 / 2 : ℝ) ≤ (((midpoint_glued_points t t' b : I) : ℝ)) := by
        let jb : Fin (m + 1) := midpoint_glued_right_point_index b hb
        have hscaled : (1 / 2 : ℝ) ≤ ((((t' jb : I) : ℝ) + 1) / 2) := by
          nlinarith [(t' jb).2.1]
        simpa [midpoint_glued_points, midpoint_glued_right_point_index, hb, midpoint_right_half, jb] using hscaled
      nlinarith
  · have hb' : ¬ b.1 < n := by
      omega
    let ia : Fin (m + 1) := midpoint_glued_right_point_index a ha
    let ib : Fin (m + 1) := midpoint_glued_right_point_index b hb'
    have habNat : a.1 ≤ b.1 := hab
    have habSub : a.1 - n ≤ b.1 - n := Nat.sub_le_sub_right habNat n
    have hit : t' ia ≤ t' ib := by
      exact ht'mono (by simpa [ia, ib, midpoint_glued_right_point_index] using habSub)
    have hscaled : ((((t' ia : I) : ℝ) + 1) / 2) ≤ ((((t' ib : I) : ℝ) + 1) / 2) := by
      nlinarith [show ((t' ia : I) : ℝ) ≤ ((t' ib : I) : ℝ) from hit]
    simpa [midpoint_glued_points, midpoint_glued_right_point_index, ha, hb', midpoint_right_half, ia, ib] using hscaled

/-- Each interval of the midpoint-glued tuple stays inside the cover
member inherited from the corresponding interval of `γ` or `δ`. -/
theorem midpoint_glued_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (ht1 : t (Fin.last n) = 1)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (t' : Fin (m + 1) → I)
    (ht'0 : t' 0 = 0)
    (u' : Fin m → TopologicalSpace.IsOpenCover.Index O)
    (hu' : ∀ k : Fin m, Set.range (δ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)) :
    ∀ k : Fin (n + m),
      Set.range
          (((γ.trans δ).subpath
            (midpoint_glued_points t t' k.castSucc)
            (midpoint_glued_points t t' k.succ))) ⊆
        O (midpoint_glued_labels u u' k) := by
  intro k
  by_cases hk : k.1 < n
  · let kLeft : Fin n := ⟨k.1, hk⟩
    have hsCast :
        midpoint_glued_points t t' k.castSucc =
          midpoint_left_half (t kLeft.castSucc) := by
      simpa [midpoint_glued_points, midpoint_glued_right_point_index, kLeft] using
        (show midpoint_glued_points t t' k.castSucc =
            midpoint_left_half (t ⟨k.1, Nat.lt_succ_of_lt hk⟩) by
          simp [midpoint_glued_points,  hk])
    have hsSucc :
        midpoint_glued_points t t' k.succ =
          midpoint_left_half (t kLeft.succ) := by
      by_cases hkSuccNat : k.1 + 1 < n
      · simpa [midpoint_glued_points, midpoint_glued_right_point_index, kLeft] using
          (show midpoint_glued_points t t' k.succ =
              midpoint_left_half (t ⟨k.1 + 1, Nat.lt_succ_of_lt hkSuccNat⟩) by
            simp [midpoint_glued_points,  hkSuccNat])
      · have hkEq : k.1 + 1 = n := by omega
        have hkLast : kLeft.succ = Fin.last n := by
          ext
          simp [kLeft, hkEq, Fin.last]
        have hkSuccNat' : ¬ k.succ.1 < n := by
          simpa using hkSuccNat
        have hkRightZero :
            midpoint_glued_right_point_index k.succ hkSuccNat' = 0 := by
          ext
          simp [midpoint_glued_right_point_index, hkEq]
        have hsSuccRaw :
            midpoint_glued_points t t' k.succ =
              midpoint_right_half (t' (midpoint_glued_right_point_index k.succ hkSuccNat')) := by
          change
            (if h : k.1 + 1 < n then
                midpoint_left_half (t ⟨k.1 + 1, Nat.lt_succ_of_lt h⟩)
              else
                midpoint_right_half (t' (midpoint_glued_right_point_index k.succ hkSuccNat'))) =
              midpoint_right_half (t' (midpoint_glued_right_point_index k.succ hkSuccNat'))
          simp [hkSuccNat]
        rw [hsSuccRaw, hkRightZero, hkLast, ht1, ht'0]
        ext
        simp [midpoint_left_half, midpoint_right_half]
    have ha : ((midpoint_glued_points t t' k.castSucc : I) : ℝ) ≤ 1 / 2 := by
      have hscaled : (((t kLeft.castSucc : I) : ℝ) / 2) ≤ 1 / 2 := by
        nlinarith [(t kLeft.castSucc).2.2]
      simpa [hsCast, midpoint_left_half] using hscaled
    have hb : ((midpoint_glued_points t t' k.succ : I) : ℝ) ≤ 1 / 2 := by
      have hscaled : (((t kLeft.succ : I) : ℝ) / 2) ≤ 1 / 2 := by
        nlinarith [(t kLeft.succ).2.2]
      simpa [hsSucc, midpoint_left_half] using hscaled
    have hstart :
        (⟨2 * midpoint_glued_points t t' k.castSucc,
            (mul_pos_mem_iff zero_lt_two).2
              ⟨(midpoint_glued_points t t' k.castSucc).2.1, ha⟩⟩ : I) =
          t kLeft.castSucc := by
      ext
      simp [hsCast, midpoint_left_half]
      ring
    have hend :
        (⟨2 * midpoint_glued_points t t' k.succ,
            (mul_pos_mem_iff zero_lt_two).2
              ⟨(midpoint_glued_points t t' k.succ).2.1, hb⟩⟩ : I) =
          t kLeft.succ := by
      ext
      simp [hsSucc, midpoint_left_half]
      ring
    have hsegment :
        Set.range
            (γ.subpath
              ⟨2 * midpoint_glued_points t t' k.castSucc,
                (mul_pos_mem_iff zero_lt_two).2
                  ⟨(midpoint_glued_points t t' k.castSucc).2.1, ha⟩⟩
              ⟨2 * midpoint_glued_points t t' k.succ,
                (mul_pos_mem_iff zero_lt_two).2
                  ⟨(midpoint_glued_points t t' k.succ).2.1, hb⟩⟩) ⊆
          O (u kLeft) := by
      simpa [hstart, hend] using hu kLeft
    -- The left block of the glued tuple is just the left subdivision scaled into `[0, 1 / 2]`.
    simpa [midpoint_glued_labels, midpoint_glued_right_label_index, hk, kLeft] using
      trans_subpath_left_range_subset γ δ
        (midpoint_glued_points t t' k.castSucc)
        (midpoint_glued_points t t' k.succ)
        ha
        hb
        hsegment
  · let kRight : Fin m := midpoint_glued_right_label_index k hk
    have hkCastSucc : ¬ k.castSucc.1 < n := by
      simpa using hk
    have hsCastRaw :
        midpoint_glued_points t t' k.castSucc =
          midpoint_right_half (t' (midpoint_glued_right_point_index k.castSucc hkCastSucc)) := by
      simp [midpoint_glued_points, midpoint_glued_right_point_index, hk]
    have hsCast :
        midpoint_glued_points t t' k.castSucc =
          midpoint_right_half (t' kRight.castSucc) := by
      exact hsCastRaw
    have hsSucc :
        midpoint_glued_points t t' k.succ =
          midpoint_right_half (t' kRight.succ) := by
      have hkSuccNat : ¬ k.1 + 1 < n := by
        omega
      have hkRightSucc :
          midpoint_glued_right_point_index k.succ hkSuccNat = kRight.succ := by
        ext
        simp [midpoint_glued_right_point_index, kRight, midpoint_glued_right_label_index]
        omega
      have hsSuccRaw :
          midpoint_glued_points t t' k.succ =
            midpoint_right_half
              (t' (midpoint_glued_right_point_index k.succ hkSuccNat)) := by
        simp [midpoint_glued_points, midpoint_glued_right_point_index, hkSuccNat]
      simpa [hkRightSucc] using hsSuccRaw
    have ha : (1 / 2 : ℝ) ≤ ((midpoint_glued_points t t' k.castSucc : I) : ℝ) := by
      have hscaled : (1 / 2 : ℝ) ≤ ((((t' kRight.castSucc : I) : ℝ) + 1) / 2) := by
        nlinarith [(t' kRight.castSucc).2.1]
      simpa [hsCast, midpoint_right_half] using hscaled
    have hb : (1 / 2 : ℝ) ≤ ((midpoint_glued_points t t' k.succ : I) : ℝ) := by
      have hscaled : (1 / 2 : ℝ) ≤ ((((t' kRight.succ : I) : ℝ) + 1) / 2) := by
        nlinarith [(t' kRight.succ).2.1]
      simpa [hsSucc, midpoint_right_half] using hscaled
    have hstart :
        (⟨2 * midpoint_glued_points t t' k.castSucc - 1,
            unitInterval.two_mul_sub_one_mem_iff.2
              ⟨ha, (midpoint_glued_points t t' k.castSucc).2.2⟩⟩ : I) =
          t' kRight.castSucc := by
      ext
      simp [hsCast, midpoint_right_half]
      ring
    have hend :
        (⟨2 * midpoint_glued_points t t' k.succ - 1,
            unitInterval.two_mul_sub_one_mem_iff.2
              ⟨hb, (midpoint_glued_points t t' k.succ).2.2⟩⟩ : I) =
          t' kRight.succ := by
      ext
      simp [hsSucc, midpoint_right_half]
      ring
    have hsegment :
        Set.range
            (δ.subpath
              ⟨2 * midpoint_glued_points t t' k.castSucc - 1,
                unitInterval.two_mul_sub_one_mem_iff.2
                  ⟨ha, (midpoint_glued_points t t' k.castSucc).2.2⟩⟩
              ⟨2 * midpoint_glued_points t t' k.succ - 1,
                unitInterval.two_mul_sub_one_mem_iff.2
                  ⟨hb, (midpoint_glued_points t t' k.succ).2.2⟩⟩) ⊆
          O (u' kRight) := by
      simpa [hstart, hend] using hu' kRight
    -- The right block of the glued tuple is the right subdivision rescaled from `[0, 1]` to
    -- `[1 / 2, 1]`.
    simpa [midpoint_glued_labels, midpoint_glued_right_label_index, hk, kRight] using
      trans_subpath_right_range_subset γ δ
        (midpoint_glued_points t t' k.castSucc)
        (midpoint_glued_points t t' k.succ)
        ha
        hb
        hsegment

/-- The midpoint-glued subdivision starts at the source of
`γ.trans δ`. -/
theorem midpoint_glued_source_eq
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (t' : Fin (m + 1) → I)
    (hn : n ≠ 0)
    (ht0 : t 0 = 0) :
    (γ.trans δ) (midpoint_glued_points t t' 0) = x := by
  rw [midpoint_glued_points_zero t t' hn ht0]
  simp

/-- The midpoint-glued subdivision ends at the target of
`γ.trans δ`. -/
theorem midpoint_glued_target_eq
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (t' : Fin (m + 1) → I)
    (ht'1 : t' (Fin.last m) = 1) :
    (γ.trans δ) (midpoint_glued_points t t' (Fin.last (n + m))) = z := by
  rw [midpoint_glued_points_last t t' ht'1]
  simp

/-- The cutpoint of the midpoint-glued tuple separating the left and
right halves. -/
noncomputable def midpoint_glued_cutpoint (n m : ℕ) : Fin (n + m + 1) :=
  ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos m)⟩

/-- The cutpoint separating the two glued subdivisions has value equal to the left subdivision length. -/
@[simp] theorem midpoint_glued_cutpoint_val (n m : ℕ) :
    (midpoint_glued_cutpoint n m).1 = n := rfl

/-- Every interval of the left-half-scaled breakpoint tuple for `γ`
already lies in the same cover member when viewed inside `γ.trans δ`. -/
theorem midpoint_left_half_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) :
    ∀ k : Fin n,
      Set.range
          (((γ.trans δ).subpath
            (midpoint_left_half (t k.castSucc))
            (midpoint_left_half (t k.succ)))) ⊆
        O (u k) := by
  intro k
  have hleft : (((midpoint_left_half (t k.castSucc) : I) : ℝ)) ≤ 1 / 2 := by
    change (((t k.castSucc : I) : ℝ) / 2) ≤ 1 / 2
    nlinarith [(t k.castSucc).2.2]
  have hright : (((midpoint_left_half (t k.succ) : I) : ℝ)) ≤ 1 / 2 := by
    change (((t k.succ : I) : ℝ) / 2) ≤ 1 / 2
    nlinarith [(t k.succ).2.2]
  have hstart :
      (⟨2 * midpoint_left_half (t k.castSucc),
          (mul_pos_mem_iff zero_lt_two).2
            ⟨(midpoint_left_half (t k.castSucc)).2.1, hleft⟩⟩ : I) =
        t k.castSucc := by
    ext
    simp [midpoint_left_half]
    ring
  have hend :
      (⟨2 * midpoint_left_half (t k.succ),
          (mul_pos_mem_iff zero_lt_two).2
            ⟨(midpoint_left_half (t k.succ)).2.1, hright⟩⟩ : I) =
        t k.succ := by
    ext
    simp [midpoint_left_half]
    ring
  -- The left-half rescaling matches the original `γ`-subpath interval-by-interval.
  exact
    trans_subpath_left_range_subset γ δ
      (midpoint_left_half (t k.castSucc))
      (midpoint_left_half (t k.succ))
      hleft
      hright
      (by simpa [hstart, hend] using hu k)

/-- Every interval of the right-half-scaled breakpoint tuple for `δ`
already lies in the same cover member when viewed inside `γ.trans δ`. -/
theorem midpoint_right_half_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {m : ℕ}
    (t' : Fin (m + 1) → I)
    (u' : Fin m → TopologicalSpace.IsOpenCover.Index O)
    (hu' : ∀ k : Fin m, Set.range (δ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)) :
    ∀ k : Fin m,
      Set.range
          (((γ.trans δ).subpath
            (midpoint_right_half (t' k.castSucc))
            (midpoint_right_half (t' k.succ)))) ⊆
        O (u' k) := by
  intro k
  have hleft : (1 / 2 : ℝ) ≤ (((midpoint_right_half (t' k.castSucc) : I) : ℝ)) := by
    change (1 / 2 : ℝ) ≤ ((((t' k.castSucc : I) : ℝ) + 1) / 2)
    nlinarith [(t' k.castSucc).2.1]
  have hright : (1 / 2 : ℝ) ≤ (((midpoint_right_half (t' k.succ) : I) : ℝ)) := by
    change (1 / 2 : ℝ) ≤ ((((t' k.succ : I) : ℝ) + 1) / 2)
    nlinarith [(t' k.succ).2.1]
  have hstart :
      (⟨2 * midpoint_right_half (t' k.castSucc) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨hleft, (midpoint_right_half (t' k.castSucc)).2.2⟩⟩ : I) =
        t' k.castSucc := by
    ext
    simp [midpoint_right_half]
    ring
  have hend :
      (⟨2 * midpoint_right_half (t' k.succ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨hright, (midpoint_right_half (t' k.succ)).2.2⟩⟩ : I) =
        t' k.succ := by
    ext
    simp [midpoint_right_half]
    ring
  -- The right-half rescaling matches the original `δ`-subpath interval-by-interval.
  exact
    trans_subpath_right_range_subset γ δ
      (midpoint_right_half (t' k.castSucc))
      (midpoint_right_half (t' k.succ))
      hleft
      hright
      (by simpa [hstart, hend] using hu' k)

/-- Evaluating `γ.trans δ` at a left-half-scaled breakpoint of `γ`
recovers the original point of `γ`. -/
theorem trans_left_half_point_eq
    {x y z : X} (γ : Path x y) (δ : Path y z)
    (a : I) :
    (γ.trans δ) (midpoint_left_half a) = γ a := by
  -- View the point evaluation as the degenerate left-half subpath formula at parameter `0`.
  have hleft : (((midpoint_left_half a : I) : ℝ)) ≤ 1 / 2 := by
    change (((a : I) : ℝ) / 2) ≤ 1 / 2
    nlinarith [a.2.2]
  have hparam :
      (⟨2 * midpoint_left_half a,
          (mul_pos_mem_iff zero_lt_two).2
            ⟨(midpoint_left_half a).2.1, hleft⟩⟩ : I) = a := by
    ext
    simp [midpoint_left_half]
    ring
  simpa [hparam] using
    trans_subpath_left_apply_eq γ δ
      (midpoint_left_half a)
      (midpoint_left_half a)
      hleft
      hleft
      0

/-- Evaluating `γ.trans δ` at a right-half-scaled breakpoint of `δ`
recovers the original point of `δ`. -/
theorem trans_right_half_point_eq
    {x y z : X} (γ : Path x y) (δ : Path y z)
    (a : I) :
    (γ.trans δ) (midpoint_right_half a) = δ a := by
  -- The right-half point formula is the degenerate right-half subpath formula at parameter `0`.
  have hright : (1 / 2 : ℝ) ≤ (((midpoint_right_half a : I) : ℝ)) := by
    change (1 / 2 : ℝ) ≤ ((((a : I) : ℝ) + 1) / 2)
    nlinarith [a.2.1]
  have hparam :
      (⟨2 * midpoint_right_half a - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨hright, (midpoint_right_half a).2.2⟩⟩ : I) = a := by
    ext
    simp [midpoint_right_half]
    ring
  simpa [hparam] using
    trans_subpath_right_apply_eq_or_midpoint γ δ
      (midpoint_right_half a)
      (midpoint_right_half a)
      hright
      hright
      0

/-- Subdividing `γ.trans δ` along the left-half-scaled tuple produces
the same raw subdivision composite as subdividing `γ` along the original tuple. -/
theorem subdivision_morphism_trans_left_half_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) :
    subdivision_morphism O hO hinter S (γ.trans δ)
        (t := fun q : Fin (n + 1) ↦ midpoint_left_half (t q))
        (u := u)
        (midpoint_left_half_subordinate γ δ t u hu) ≍
      subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu := by
  induction n with
  | zero =>
      -- Both zero-step subdivision composites are identities once their source objects are
      -- identified by the left-half point evaluation.
      have hobj :
          chosen_cover_object O hO S ((γ.trans δ) (midpoint_left_half (t 0))) =
            chosen_cover_object O hO S (γ (t 0)) := by
        simpa using
          congrArg (fun p : X ↦ chosen_cover_object O hO S p)
            (trans_left_half_point_eq γ δ (t 0))
      exact
        (CategoryTheory.eqToHom_heq_id_dom
          (chosen_cover_object O hO S ((γ.trans δ) (midpoint_left_half (t 0))))
          (chosen_cover_object O hO S (γ (t 0)))
          hobj).symm.trans <|
          (CategoryTheory.eqToHom_heq_id_cod
            (chosen_cover_object O hO S ((γ.trans δ) (midpoint_left_half (t 0))))
            (chosen_cover_object O hO S (γ (t 0)))
            hobj)
  | succ n ih =>
      -- Unfold both recursive composites once, apply the induction hypothesis to the prefix, and
      -- compare the terminal local factors by pointwise equality of the rescaled subpaths.
      rw [subdivision_morphism, subdivision_morphism]
      have hprefix :
          subdivision_morphism O hO hinter S (γ.trans δ)
              (t := fun q : Fin (n + 1) ↦ midpoint_left_half (t q.castSucc))
              (u := fun q : Fin n ↦ u q.castSucc)
              (fun q : Fin n ↦ midpoint_left_half_subordinate γ δ t u hu q.castSucc) ≍
            subdivision_morphism O hO hinter S γ
              (t := fun q : Fin (n + 1) ↦ t q.castSucc)
              (u := fun q : Fin n ↦ u q.castSucc)
              (fun q : Fin n ↦ hu q.castSucc) := by
        simpa using
          ih
            (t := fun q : Fin (n + 1) ↦ t q.castSucc)
            (u := fun q : Fin n ↦ u q.castSucc)
            (hu := fun q : Fin n ↦ hu q.castSucc)
      have hlast :
          local_subpath_morphism O hO hinter S (γ.trans δ)
              (midpoint_left_half (t (Fin.castSucc (Fin.last n))))
              (midpoint_left_half (t (Fin.last (n + 1))))
              (u (Fin.last n))
              (midpoint_left_half_subordinate γ δ t u hu (Fin.last n)) ≍
            local_subpath_morphism O hO hinter S γ
              (t (Fin.castSucc (Fin.last n)))
              (t (Fin.last (n + 1)))
              (u (Fin.last n))
              (hu (Fin.last n)) := by
        have hleft :
            (((midpoint_left_half (t (Fin.castSucc (Fin.last n))) : I) : ℝ)) ≤ 1 / 2 := by
          change ((((t (Fin.castSucc (Fin.last n)) : I) : ℝ)) / 2) ≤ 1 / 2
          nlinarith [(t (Fin.castSucc (Fin.last n))).2.2]
        have hright :
            (((midpoint_left_half (t (Fin.last (n + 1))) : I) : ℝ)) ≤ 1 / 2 := by
          change ((((t (Fin.last (n + 1)) : I) : ℝ)) / 2) ≤ 1 / 2
          nlinarith [(t (Fin.last (n + 1))).2.2]
        have hstart :
            (⟨2 * midpoint_left_half (t (Fin.castSucc (Fin.last n))),
                (mul_pos_mem_iff zero_lt_two).2
                  ⟨(midpoint_left_half (t (Fin.castSucc (Fin.last n)))).2.1, hleft⟩⟩ : I) =
              t (Fin.castSucc (Fin.last n)) := by
          ext
          simp [midpoint_left_half]
          ring
        have hend :
            (⟨2 * midpoint_left_half (t (Fin.last (n + 1))),
                (mul_pos_mem_iff zero_lt_two).2
                  ⟨(midpoint_left_half (t (Fin.last (n + 1)))).2.1, hright⟩⟩ : I) =
              t (Fin.last (n + 1)) := by
          ext
          simp [midpoint_left_half]
          ring
        exact
          local_subpath_morphism_heq_of_subpath_eq
            (hO := hO)
            (hinter := hinter)
            (S := S)
            (γ := γ.trans δ)
            (a := midpoint_left_half (t (Fin.castSucc (Fin.last n))))
            (b := midpoint_left_half (t (Fin.last (n + 1))))
            (γ' := γ)
            (a' := t (Fin.castSucc (Fin.last n)))
            (b' := t (Fin.last (n + 1)))
            (i := u (Fin.last n))
            (hsub := midpoint_left_half_subordinate γ δ t u hu (Fin.last n))
            (hsub' := hu (Fin.last n))
            (fun s ↦ by
              calc
                (γ.trans δ).subpath
                    (midpoint_left_half (t (Fin.castSucc (Fin.last n))))
                    (midpoint_left_half (t (Fin.last (n + 1))))
                    s =
                  γ.subpath
                    ⟨2 * midpoint_left_half (t (Fin.castSucc (Fin.last n))),
                      (mul_pos_mem_iff zero_lt_two).2
                        ⟨(midpoint_left_half (t (Fin.castSucc (Fin.last n)))).2.1, hleft⟩⟩
                    ⟨2 * midpoint_left_half (t (Fin.last (n + 1))),
                      (mul_pos_mem_iff zero_lt_two).2
                        ⟨(midpoint_left_half (t (Fin.last (n + 1)))).2.1, hright⟩⟩
                    s := by
                  exact
                    trans_subpath_left_apply_eq γ δ
                      (midpoint_left_half (t (Fin.castSucc (Fin.last n))))
                      (midpoint_left_half (t (Fin.last (n + 1))))
                      hleft
                      hright
                      s
                _ =
                  γ.subpath
                    (t (Fin.castSucc (Fin.last n)))
                    (t (Fin.last (n + 1)))
                    s := by
                  rw [hstart, hend])
      have hsrc :
          chosen_cover_object O hO S ((γ.trans δ) (midpoint_left_half (t 0))) =
            chosen_cover_object O hO S (γ (t 0)) := by
        simpa using
          congrArg (fun p : X ↦ chosen_cover_object O hO S p)
            (trans_left_half_point_eq γ δ (t 0))
      have hmid :
          chosen_cover_object O hO S
              ((γ.trans δ) (midpoint_left_half (t (Fin.castSucc (Fin.last n))))) =
            chosen_cover_object O hO S (γ (t (Fin.castSucc (Fin.last n)))) := by
        simpa using
          congrArg (fun p : X ↦ chosen_cover_object O hO S p)
            (trans_left_half_point_eq γ δ (t (Fin.castSucc (Fin.last n))))
      have htgt :
          chosen_cover_object O hO S
              ((γ.trans δ) (midpoint_left_half (t (Fin.last (n + 1))))) =
            chosen_cover_object O hO S (γ (t (Fin.last (n + 1)))) := by
        simpa using
          congrArg (fun p : X ↦ chosen_cover_object O hO S p)
            (trans_left_half_point_eq γ δ (t (Fin.last (n + 1))))
      exact CategoryTheory.heq_comp hsrc hmid htgt hprefix hlast

/-- Subdividing `γ.trans δ` along the right-half-scaled tuple produces
the same raw subdivision composite as subdividing `δ` along the original tuple. -/
theorem subdivision_morphism_trans_right_half_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {m : ℕ}
    (t' : Fin (m + 1) → I)
    (u' : Fin m → TopologicalSpace.IsOpenCover.Index O)
    (hu' : ∀ k : Fin m, Set.range (δ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)) :
    subdivision_morphism O hO hinter S (γ.trans δ)
        (t := fun q : Fin (m + 1) ↦ midpoint_right_half (t' q))
        (u := u')
        (midpoint_right_half_subordinate γ δ t' u' hu') ≍
      subdivision_morphism O hO hinter S δ
        (t := t')
        (u := u')
        hu' := by
  induction m with
  | zero =>
      -- The empty right-half subdivision is again just the identity after endpoint identification.
      have hobj :
          chosen_cover_object O hO S ((γ.trans δ) (midpoint_right_half (t' 0))) =
            chosen_cover_object O hO S (δ (t' 0)) := by
        simpa using
          congrArg (fun p : X ↦ chosen_cover_object O hO S p)
            (trans_right_half_point_eq γ δ (t' 0))
      exact
        (CategoryTheory.eqToHom_heq_id_dom
          (chosen_cover_object O hO S ((γ.trans δ) (midpoint_right_half (t' 0))))
          (chosen_cover_object O hO S (δ (t' 0)))
          hobj).symm.trans <|
          (CategoryTheory.eqToHom_heq_id_cod
            (chosen_cover_object O hO S ((γ.trans δ) (midpoint_right_half (t' 0))))
            (chosen_cover_object O hO S (δ (t' 0)))
            hobj)
  | succ m ih =>
      -- The recursive prefix and the terminal local factor both match the original subdivision of
      -- `δ` after the right-half reparameterization is normalized.
      rw [subdivision_morphism, subdivision_morphism]
      have hprefix :
          subdivision_morphism O hO hinter S (γ.trans δ)
              (t := fun q : Fin (m + 1) ↦ midpoint_right_half (t' q.castSucc))
              (u := fun q : Fin m ↦ u' q.castSucc)
              (fun q : Fin m ↦ midpoint_right_half_subordinate γ δ t' u' hu' q.castSucc) ≍
            subdivision_morphism O hO hinter S δ
              (t := fun q : Fin (m + 1) ↦ t' q.castSucc)
              (u := fun q : Fin m ↦ u' q.castSucc)
              (fun q : Fin m ↦ hu' q.castSucc) := by
        simpa using
          ih
            (t' := fun q : Fin (m + 1) ↦ t' q.castSucc)
            (u' := fun q : Fin m ↦ u' q.castSucc)
            (hu' := fun q : Fin m ↦ hu' q.castSucc)
      have hlast :
          local_subpath_morphism O hO hinter S (γ.trans δ)
              (midpoint_right_half (t' (Fin.castSucc (Fin.last m))))
              (midpoint_right_half (t' (Fin.last (m + 1))))
              (u' (Fin.last m))
              (midpoint_right_half_subordinate γ δ t' u' hu' (Fin.last m)) ≍
            local_subpath_morphism O hO hinter S δ
              (t' (Fin.castSucc (Fin.last m)))
              (t' (Fin.last (m + 1)))
              (u' (Fin.last m))
              (hu' (Fin.last m)) := by
        have hleft :
            (1 / 2 : ℝ) ≤ (((midpoint_right_half (t' (Fin.castSucc (Fin.last m))) : I) : ℝ)) := by
          change (1 / 2 : ℝ) ≤ ((((t' (Fin.castSucc (Fin.last m)) : I) : ℝ) + 1) / 2)
          nlinarith [(t' (Fin.castSucc (Fin.last m))).2.1]
        have hright :
            (1 / 2 : ℝ) ≤ (((midpoint_right_half (t' (Fin.last (m + 1))) : I) : ℝ)) := by
          change (1 / 2 : ℝ) ≤ ((((t' (Fin.last (m + 1)) : I) : ℝ) + 1) / 2)
          nlinarith [(t' (Fin.last (m + 1))).2.1]
        have hstart :
            (⟨2 * midpoint_right_half (t' (Fin.castSucc (Fin.last m))) - 1,
                unitInterval.two_mul_sub_one_mem_iff.2
                  ⟨hleft, (midpoint_right_half (t' (Fin.castSucc (Fin.last m)))).2.2⟩⟩ : I) =
              t' (Fin.castSucc (Fin.last m)) := by
          ext
          simp [midpoint_right_half]
          ring
        have hend :
            (⟨2 * midpoint_right_half (t' (Fin.last (m + 1))) - 1,
                unitInterval.two_mul_sub_one_mem_iff.2
                  ⟨hright, (midpoint_right_half (t' (Fin.last (m + 1)))).2.2⟩⟩ : I) =
              t' (Fin.last (m + 1)) := by
          ext
          simp [midpoint_right_half]
          ring
        exact
          local_subpath_morphism_heq_of_subpath_eq
            (hO := hO)
            (hinter := hinter)
            (S := S)
            (γ := γ.trans δ)
            (a := midpoint_right_half (t' (Fin.castSucc (Fin.last m))))
            (b := midpoint_right_half (t' (Fin.last (m + 1))))
            (γ' := δ)
            (a' := t' (Fin.castSucc (Fin.last m)))
            (b' := t' (Fin.last (m + 1)))
            (i := u' (Fin.last m))
            (hsub := midpoint_right_half_subordinate γ δ t' u' hu' (Fin.last m))
            (hsub' := hu' (Fin.last m))
            (fun s ↦ by
              calc
                (γ.trans δ).subpath
                    (midpoint_right_half (t' (Fin.castSucc (Fin.last m))))
                    (midpoint_right_half (t' (Fin.last (m + 1))))
                    s =
                  δ.subpath
                    ⟨2 * midpoint_right_half (t' (Fin.castSucc (Fin.last m))) - 1,
                      unitInterval.two_mul_sub_one_mem_iff.2
                        ⟨hleft, (midpoint_right_half (t' (Fin.castSucc (Fin.last m)))).2.2⟩⟩
                    ⟨2 * midpoint_right_half (t' (Fin.last (m + 1))) - 1,
                      unitInterval.two_mul_sub_one_mem_iff.2
                        ⟨hright, (midpoint_right_half (t' (Fin.last (m + 1)))).2.2⟩⟩
                    s := by
                  exact
                    trans_subpath_right_apply_eq_or_midpoint γ δ
                      (midpoint_right_half (t' (Fin.castSucc (Fin.last m))))
                      (midpoint_right_half (t' (Fin.last (m + 1))))
                      hleft
                      hright
                      s
                _ =
                  δ.subpath
                    (t' (Fin.castSucc (Fin.last m)))
                    (t' (Fin.last (m + 1)))
                    s := by
                  rw [hstart, hend])
      have hsrc :
          chosen_cover_object O hO S ((γ.trans δ) (midpoint_right_half (t' 0))) =
            chosen_cover_object O hO S (δ (t' 0)) := by
        simpa using
          congrArg (fun p : X ↦ chosen_cover_object O hO S p)
            (trans_right_half_point_eq γ δ (t' 0))
      have hmid :
          chosen_cover_object O hO S
              ((γ.trans δ) (midpoint_right_half (t' (Fin.castSucc (Fin.last m))))) =
            chosen_cover_object O hO S (δ (t' (Fin.castSucc (Fin.last m)))) := by
        simpa using
          congrArg (fun p : X ↦ chosen_cover_object O hO S p)
            (trans_right_half_point_eq γ δ (t' (Fin.castSucc (Fin.last m))))
      have htgt :
          chosen_cover_object O hO S
              ((γ.trans δ) (midpoint_right_half (t' (Fin.last (m + 1))))) =
            chosen_cover_object O hO S (δ (t' (Fin.last (m + 1)))) := by
        simpa using
          congrArg (fun p : X ↦ chosen_cover_object O hO S p)
            (trans_right_half_point_eq γ δ (t' (Fin.last (m + 1))))
      exact CategoryTheory.heq_comp hsrc hmid htgt hprefix hlast

/-- The literal prefix of the midpoint-glued tuple up to the midpoint is
exactly the left-half rescaling of `t`. -/
private theorem midpoint_glued_prefix_points_eq_left_half
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (t' : Fin (m + 1) → I)
    (ht1 : t (Fin.last n) = 1)
    (ht'0 : t' 0 = 0) :
    shared_tuple_prefix_points
        (midpoint_glued_points t t')
        (midpoint_glued_cutpoint n m) =
      fun q : Fin (n + 1) ↦ midpoint_left_half (t q) := by
  funext q
  cases q using Fin.lastCases with
  | last =>
      have hnot : ¬ n < n := by omega
      have hzero :
          midpoint_glued_right_point_index (midpoint_glued_cutpoint n m) hnot = 0 := by
        ext
        simp [midpoint_glued_right_point_index, midpoint_glued_cutpoint]
      change midpoint_glued_points t t' (midpoint_glued_cutpoint n m) =
          midpoint_left_half (t (Fin.last n))
      rw [show midpoint_glued_points t t' (midpoint_glued_cutpoint n m) =
          midpoint_right_half (t' (midpoint_glued_right_point_index (midpoint_glued_cutpoint n m) hnot)) by
          simp [midpoint_glued_points, midpoint_glued_right_point_index, midpoint_glued_cutpoint]]
      rw [hzero, ht'0, ht1]
      ext
      simp [midpoint_left_half, midpoint_right_half]
  | cast q =>
      have hq : q.val < n := q.isLt
      change midpoint_glued_points t t' ⟨q.val, by omega⟩ =
        midpoint_left_half (t q.castSucc)
      simp [midpoint_glued_points, midpoint_glued_cutpoint, hq, midpoint_left_half]
      rfl

/-- The literal prefix labels of the midpoint-glued tuple are exactly
the original labels `u`. -/
private theorem midpoint_glued_prefix_labels_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {n m : ℕ}
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (u' : Fin m → TopologicalSpace.IsOpenCover.Index O) :
    shared_tuple_prefix_labels
        (midpoint_glued_labels u u')
        (midpoint_glued_cutpoint n m) =
      u := by
  funext q
  have hq : q.val < n := q.isLt
  simp [shared_tuple_prefix_labels, midpoint_glued_labels, midpoint_glued_cutpoint, hq]
  rfl

/-- The literal suffix of the midpoint-glued tuple starting at the
midpoint is exactly the right-half rescaling of `t'`. -/
private theorem midpoint_glued_suffix_points_cast_eq_right_half
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (t' : Fin (m + 1) → I) :
    (fun q : Fin (m + 1) ↦
      shared_tuple_suffix_points
          (midpoint_glued_points t t')
          (midpoint_glued_cutpoint n m)
          ⟨q.1, by
            have hlen : n + m - n + 1 = m + 1 := by omega
            simpa [hlen] using q.is_lt⟩) =
      fun q : Fin (m + 1) ↦ midpoint_right_half (t' q) := by
  funext q
  have hnot :
      ¬ (n + q.1) < n := by
    omega
  simp [shared_tuple_suffix_points, midpoint_glued_points, midpoint_glued_cutpoint, hnot,
    ]

/-- The literal suffix labels of the midpoint-glued tuple are exactly
the original labels `u'`. -/
private theorem midpoint_glued_suffix_labels_cast_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {n m : ℕ}
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (u' : Fin m → TopologicalSpace.IsOpenCover.Index O) :
    (fun q : Fin m ↦
      shared_tuple_suffix_labels
          (midpoint_glued_labels u u')
          (midpoint_glued_cutpoint n m)
          ⟨q.1, by
            have hlen : n + m - n = m := by omega
            simp [hlen] ⟩) =
      u' := by
  funext q
  have hnot :
      ¬ (n + q.1) < n := by
    omega
  simp [shared_tuple_suffix_labels, midpoint_glued_labels, midpoint_glued_cutpoint, hnot,
    ]

/-- The explicit midpoint-glued subdivision should split at the midpoint
into the original explicit subdivisions of `γ` and `δ`. -/
private theorem midpoint_split_morphism_comparison
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (hn : n ≠ 0)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1)
    (htmono : Monotone t)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (hx : γ (t 0) = x)
    (hy : γ (t (Fin.last n)) = y)
    (t' : Fin (m + 1) → I)
    (hm : m ≠ 0)
    (ht'0 : t' 0 = 0)
    (ht'1 : t' (Fin.last m) = 1)
    (ht'mono : Monotone t')
    (u' : Fin m → TopologicalSpace.IsOpenCover.Index O)
    (hu' : ∀ k : Fin m, Set.range (δ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k))
    (hy' : δ (t' 0) = y)
    (hz : δ (t' (Fin.last m)) = z) :
    normalized_subdivision_morphism O hO hinter S (γ.trans δ)
        (midpoint_glued_points t t')
        (midpoint_glued_labels u u')
        (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
        (midpoint_glued_source_eq γ δ t t' hn ht0)
        (midpoint_glued_target_eq γ δ t t' ht'1) =
      normalized_subdivision_morphism O hO hinter S γ t u hu hx hy ≫
        normalized_subdivision_morphism O hO hinter S δ t' u' hu' hy' hz := by
  let _ := hm
  let _ := htmono
  let _ := ht'mono
  let kPoint := midpoint_glued_cutpoint n m
  have hkPoint : kPoint ≠ Fin.last (n + m) := by
    intro hk
    have hval := congrArg Fin.val hk
    simp [kPoint, midpoint_glued_cutpoint, Fin.last] at hval
    omega
  have hglued_raw :
      normalized_subdivision_morphism O hO hinter S (γ.trans δ)
          (midpoint_glued_points t t')
          (midpoint_glued_labels u u')
          (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
          (midpoint_glued_source_eq γ δ t t' hn ht0)
          (midpoint_glued_target_eq γ δ t t' ht'1) ≍
        subdivision_morphism O hO hinter S (γ.trans δ)
          (t := midpoint_glued_points t t')
          (u := midpoint_glued_labels u u')
          (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu') := by
    -- First strip the endpoint transports from the normalized glued subdivision.
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        (normalized_subdivision_morphism O hO hinter S (γ.trans δ)
          (midpoint_glued_points t t')
          (midpoint_glued_labels u u')
          (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
          (midpoint_glued_source_eq γ δ t t' hn ht0)
          (midpoint_glued_target_eq γ δ t t' ht'1))
        (subdivision_morphism O hO hinter S (γ.trans δ)
          (t := midpoint_glued_points t t')
          (u := midpoint_glued_labels u u')
          (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu'))
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
          (midpoint_glued_source_eq γ δ t t' hn ht0)).symm
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
          (midpoint_glued_target_eq γ δ t t' ht'1)).symm).1 rfl
  have hsplit :
      subdivision_morphism O hO hinter S (γ.trans δ)
          (t := midpoint_glued_points t t')
          (u := midpoint_glued_labels u u')
          (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu') ≍
        subdivision_morphism O hO hinter S (γ.trans δ)
            (t := shared_tuple_prefix_points (midpoint_glued_points t t') kPoint)
            (u := shared_tuple_prefix_labels (midpoint_glued_labels u u') kPoint)
            (shared_tuple_prefix_subordinate
              (γ.trans δ)
            (midpoint_glued_points t t')
            (midpoint_glued_labels u u')
            (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
            kPoint) ≫
          subdivision_morphism O hO hinter S (γ.trans δ)
            (t := shared_tuple_suffix_points (midpoint_glued_points t t') kPoint)
            (u := shared_tuple_suffix_labels (midpoint_glued_labels u u') kPoint)
            (shared_tuple_suffix_subordinate
              (γ.trans δ)
              (midpoint_glued_points t t')
              (midpoint_glued_labels u u')
              (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
              kPoint) := by
    -- Split the raw glued subdivision once at the midpoint cutpoint.
    exact
      subdivision_morphism_literal_nonterminal_cutpoint_reassembly_heq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ.trans δ)
        (w := midpoint_glued_points t t')
        (v := midpoint_glued_labels u u')
        (hv := midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
        (kPoint := kPoint)
        hkPoint
  have hnormγ_raw :
      normalized_subdivision_morphism O hO hinter S γ t u hu hx hy ≍
        subdivision_morphism O hO hinter S γ
          (t := t)
          (u := u)
          hu := by
    -- Remove the endpoint transports from the explicit subdivision of `γ`.
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        (normalized_subdivision_morphism O hO hinter S γ t u hu hx hy)
        (subdivision_morphism O hO hinter S γ
          (t := t)
          (u := u)
          hu)
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hx).symm
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hy).symm).1 rfl
  have hnormδ_raw :
      normalized_subdivision_morphism O hO hinter S δ t' u' hu' hy' hz ≍
        subdivision_morphism O hO hinter S δ
          (t := t')
          (u := u')
          hu' := by
    -- Remove the endpoint transports from the explicit subdivision of `δ`.
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        (normalized_subdivision_morphism O hO hinter S δ t' u' hu' hy' hz)
        (subdivision_morphism O hO hinter S δ
          (t := t')
          (u := u')
          hu')
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hy').symm
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hz).symm).1 rfl
  have hprefix_half :
      subdivision_morphism O hO hinter S (γ.trans δ)
          (t := shared_tuple_prefix_points (midpoint_glued_points t t') kPoint)
          (u := shared_tuple_prefix_labels (midpoint_glued_labels u u') kPoint)
          (shared_tuple_prefix_subordinate
            (γ.trans δ)
            (midpoint_glued_points t t')
            (midpoint_glued_labels u u')
            (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
            kPoint) ≍
        subdivision_morphism O hO hinter S (γ.trans δ)
          (t := fun q : Fin (n + 1) ↦ midpoint_left_half (t q))
          (u := u)
          (midpoint_left_half_subordinate γ δ t u hu) := by
    -- Rewrite the literal midpoint prefix to the already normalized left-half tuple.
    exact
      subdivision_morphism_heq_of_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ.trans δ)
        (ht := midpoint_glued_prefix_points_eq_left_half t t' ht1 ht'0)
        (hu := midpoint_glued_prefix_labels_eq u u')
  have hsuffix_half :
      subdivision_morphism O hO hinter S (γ.trans δ)
          (t := shared_tuple_suffix_points (midpoint_glued_points t t') kPoint)
          (u := shared_tuple_suffix_labels (midpoint_glued_labels u u') kPoint)
          (shared_tuple_suffix_subordinate
            (γ.trans δ)
            (midpoint_glued_points t t')
            (midpoint_glued_labels u u')
            (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
            kPoint) ≍
        subdivision_morphism O hO hinter S (γ.trans δ)
          (t := fun q : Fin (m + 1) ↦ midpoint_right_half (t' q))
          (u := u')
          (midpoint_right_half_subordinate γ δ t' u' hu') := by
    let tCast : Fin (m + 1) → I := fun q ↦
      shared_tuple_suffix_points (midpoint_glued_points t t') kPoint ⟨q.1, by
        have hlen : n + m - kPoint.1 + 1 = m + 1 := by
          simp [kPoint, midpoint_glued_cutpoint]
        simpa [hlen] using q.is_lt⟩
    let uCast : Fin m → TopologicalSpace.IsOpenCover.Index O := fun q ↦
      shared_tuple_suffix_labels (midpoint_glued_labels u u') kPoint ⟨q.1, by
        have hlen : n + m - kPoint.1 = m := by
          simp [kPoint, midpoint_glued_cutpoint]
        simp [hlen] ⟩
    have hcast :
        subdivision_morphism O hO hinter S (γ.trans δ)
            (t := shared_tuple_suffix_points (midpoint_glued_points t t') kPoint)
            (u := shared_tuple_suffix_labels (midpoint_glued_labels u u') kPoint)
            (shared_tuple_suffix_subordinate
              (γ.trans δ)
              (midpoint_glued_points t t')
              (midpoint_glued_labels u u')
              (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
              kPoint) ≍
          subdivision_morphism O hO hinter S (γ.trans δ)
            (t := tCast)
            (u := uCast)
            (fun q : Fin m ↦
              shared_tuple_suffix_subordinate
                (γ.trans δ)
                (midpoint_glued_points t t')
                (midpoint_glued_labels u u')
                (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
                kPoint
                ⟨q.1, by
                  have hlen : n + m - kPoint.1 = m := by
                    simp [kPoint, midpoint_glued_cutpoint]
                  simp [hlen] ⟩) := by
      -- Transport the literal midpoint suffix to the exact `Fin (m + 1)` / `Fin m` input lengths.
      have ht :
          shared_tuple_suffix_points (midpoint_glued_points t t') kPoint =
            fun q ↦ tCast (Fin.cast (by
              have hlen : n + m - kPoint.1 + 1 = m + 1 := by
                simp [kPoint, midpoint_glued_cutpoint]
              exact hlen) q) := by
        funext q
        simp [tCast]
      have huCast :
          shared_tuple_suffix_labels (midpoint_glued_labels u u') kPoint =
            fun q ↦ uCast (Fin.cast (by
              have hlen : n + m - kPoint.1 = m := by
                simp [kPoint, midpoint_glued_cutpoint]
              exact hlen) q) := by
        funext q
        simp [uCast]
      exact
        subdivision_morphism_heq_of_cast_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ.trans δ)
          (hn := by
            simp [kPoint, midpoint_glued_cutpoint])
          (ht := ht)
          (hu := huCast)
    have hcast_eq :
        subdivision_morphism O hO hinter S (γ.trans δ)
            (t := tCast)
            (u := uCast)
            (fun q : Fin m ↦
              shared_tuple_suffix_subordinate
                (γ.trans δ)
                (midpoint_glued_points t t')
                (midpoint_glued_labels u u')
                (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
                kPoint
                ⟨q.1, by
                  have hlen : n + m - kPoint.1 = m := by
                    simp [kPoint, midpoint_glued_cutpoint]
                  simp [hlen] ⟩) ≍
          subdivision_morphism O hO hinter S (γ.trans δ)
            (t := fun q : Fin (m + 1) ↦ midpoint_right_half (t' q))
            (u := u')
            (midpoint_right_half_subordinate γ δ t' u' hu') := by
      -- Once the suffix is reindexed to length `m`, the explicit right-half tuple equality applies.
      exact
        subdivision_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ.trans δ)
          (ht := midpoint_glued_suffix_points_cast_eq_right_half t t')
          (hu := midpoint_glued_suffix_labels_cast_eq u u')
    exact hcast.trans hcast_eq
  have hprefix_norm :
      subdivision_morphism O hO hinter S (γ.trans δ)
          (t := shared_tuple_prefix_points (midpoint_glued_points t t') kPoint)
          (u := shared_tuple_prefix_labels (midpoint_glued_labels u u') kPoint)
          (shared_tuple_prefix_subordinate
            (γ.trans δ)
            (midpoint_glued_points t t')
            (midpoint_glued_labels u u')
            (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
            kPoint) ≍
        normalized_subdivision_morphism O hO hinter S γ t u hu hx hy := by
    -- After normalizing the prefix tuple, the left-half comparison identifies it with `γ`.
    exact
      hprefix_half.trans <|
        (subdivision_morphism_trans_left_half_heq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (δ := δ)
          (t := t)
          (u := u)
          (hu := hu)).trans hnormγ_raw.symm
  have hsuffix_norm :
      subdivision_morphism O hO hinter S (γ.trans δ)
          (t := shared_tuple_suffix_points (midpoint_glued_points t t') kPoint)
          (u := shared_tuple_suffix_labels (midpoint_glued_labels u u') kPoint)
          (shared_tuple_suffix_subordinate
            (γ.trans δ)
            (midpoint_glued_points t t')
            (midpoint_glued_labels u u')
            (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
            kPoint) ≍
        normalized_subdivision_morphism O hO hinter S δ t' u' hu' hy' hz := by
    -- The suffix comparison is symmetric on the right half.
    exact
      hsuffix_half.trans <|
        (subdivision_morphism_trans_right_half_heq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (δ := δ)
          (t' := t')
          (u' := u')
          (hu' := hu')).trans hnormδ_raw.symm
  have hsrc :
      chosen_cover_object O hO S
          ((γ.trans δ)
            (shared_tuple_prefix_points (midpoint_glued_points t t') kPoint 0)) =
        chosen_cover_object O hO S x := by
    have hpoint :
        shared_tuple_prefix_points (midpoint_glued_points t t') kPoint 0 =
          midpoint_left_half (t 0) := by
      simpa [kPoint] using!
        congrArg (fun f : Fin (n + 1) → I ↦ f 0)
          (midpoint_glued_prefix_points_eq_left_half t t' ht1 ht'0)
    calc
      chosen_cover_object O hO S
          ((γ.trans δ)
            (shared_tuple_prefix_points (midpoint_glued_points t t') kPoint 0)) =
        chosen_cover_object O hO S ((γ.trans δ) (midpoint_left_half (t 0))) := by
          rw [hpoint]
      _ = chosen_cover_object O hO S (γ (t 0)) := by
          simpa using
            congrArg (fun p : X ↦ chosen_cover_object O hO S p)
              (trans_left_half_point_eq γ δ (t 0))
      _ = chosen_cover_object O hO S x := by
          simp [hx]
  have hmid :
      chosen_cover_object O hO S
          ((γ.trans δ)
            (shared_tuple_prefix_points (midpoint_glued_points t t') kPoint
              (Fin.last n))) =
        chosen_cover_object O hO S y := by
    have hpoint :
        shared_tuple_prefix_points (midpoint_glued_points t t') kPoint (Fin.last n) =
          midpoint_left_half (t (Fin.last n)) := by
      simpa [kPoint] using
        congrArg (fun f : Fin (n + 1) → I ↦ f (Fin.last n))
          (midpoint_glued_prefix_points_eq_left_half t t' ht1 ht'0)
    calc
      chosen_cover_object O hO S
          ((γ.trans δ)
            (shared_tuple_prefix_points (midpoint_glued_points t t') kPoint
              (Fin.last n))) =
        chosen_cover_object O hO S ((γ.trans δ) (midpoint_left_half (t (Fin.last n)))) := by
          rw [hpoint]
      _ = chosen_cover_object O hO S (γ (t (Fin.last n))) := by
          simpa using
            congrArg (fun p : X ↦ chosen_cover_object O hO S p)
              (trans_left_half_point_eq γ δ (t (Fin.last n)))
      _ = chosen_cover_object O hO S y := by
          simp [hy]
  have htgt :
      chosen_cover_object O hO S
          ((γ.trans δ)
            (shared_tuple_suffix_points (midpoint_glued_points t t') kPoint
              (Fin.last (n + m - kPoint.1)))) =
        chosen_cover_object O hO S z := by
    have hpoint :
        shared_tuple_suffix_points (midpoint_glued_points t t') kPoint
            (Fin.last (n + m - kPoint.1)) =
          midpoint_right_half (t' (Fin.last m)) := by
      let qLast : Fin (n + m - kPoint.1 + 1) := ⟨(Fin.last m).1, by
        have hlen : n + m - kPoint.1 + 1 = m + 1 := by
          simp [kPoint, midpoint_glued_cutpoint]
        simp [hlen] ⟩
      have hqLast : qLast = Fin.last (n + m - kPoint.1) := by
        ext
        simp [qLast, kPoint, midpoint_glued_cutpoint, Fin.last]
      have hpointCast :
          shared_tuple_suffix_points (midpoint_glued_points t t') kPoint qLast =
            midpoint_right_half (t' (Fin.last m)) := by
        simpa [qLast, kPoint] using
          congrArg (fun f : Fin (m + 1) → I ↦ f (Fin.last m))
            (midpoint_glued_suffix_points_cast_eq_right_half t t')
      simpa [hqLast] using hpointCast
    calc
      chosen_cover_object O hO S
          ((γ.trans δ)
            (shared_tuple_suffix_points (midpoint_glued_points t t') kPoint
              (Fin.last (n + m - kPoint.1)))) =
        chosen_cover_object O hO S ((γ.trans δ) (midpoint_right_half (t' (Fin.last m)))) := by
          rw [hpoint]
      _ = chosen_cover_object O hO S (δ (t' (Fin.last m))) := by
          simpa using
            congrArg (fun p : X ↦ chosen_cover_object O hO S p)
              (trans_right_half_point_eq γ δ (t' (Fin.last m)))
      _ = chosen_cover_object O hO S z := by
          simp [hz]
  have hsplit_norm :
      subdivision_morphism O hO hinter S (γ.trans δ)
          (t := shared_tuple_prefix_points (midpoint_glued_points t t') kPoint)
          (u := shared_tuple_prefix_labels (midpoint_glued_labels u u') kPoint)
          (shared_tuple_prefix_subordinate
            (γ.trans δ)
            (midpoint_glued_points t t')
            (midpoint_glued_labels u u')
            (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
            kPoint) ≫
        subdivision_morphism O hO hinter S (γ.trans δ)
          (t := shared_tuple_suffix_points (midpoint_glued_points t t') kPoint)
          (u := shared_tuple_suffix_labels (midpoint_glued_labels u u') kPoint)
          (shared_tuple_suffix_subordinate
            (γ.trans δ)
            (midpoint_glued_points t t')
            (midpoint_glued_labels u u')
            (midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu')
            kPoint) ≍
        normalized_subdivision_morphism O hO hinter S γ t u hu hx hy ≫
          normalized_subdivision_morphism O hO hinter S δ t' u' hu' hy' hz := by
    -- Compose the two half-comparisons only after both halves have been normalized to the
    -- explicit subdivision composites of `γ` and `δ`.
    exact CategoryTheory.heq_comp hsrc hmid htgt hprefix_norm hsuffix_norm
  exact eq_of_heq (hglued_raw.trans (hsplit.trans hsplit_norm))

/-- Explicit subdivisions of two composable paths can be glued at the
midpoint to produce explicit breakpoint and cover-label data for the concatenated path. -/
theorem midpoint_glued_subdivision_data
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (hn : n ≠ 0)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1)
    (htmono : Monotone t)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (t' : Fin (m + 1) → I)
    (ht'0 : t' 0 = 0)
    (ht'1 : t' (Fin.last m) = 1)
    (ht'mono : Monotone t')
    (u' : Fin m → TopologicalSpace.IsOpenCover.Index O)
    (hu' : ∀ k : Fin m, Set.range (δ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)) :
    ∃ s : Fin (n + m + 1) → I,
      s 0 = 0 ∧
      s (Fin.last (n + m)) = 1 ∧
      Monotone s ∧
      ∃ v : Fin (n + m) → TopologicalSpace.IsOpenCover.Index O,
        (∀ k : Fin (n + m),
            Set.range (((γ.trans δ).subpath (s k.castSucc) (s k.succ))) ⊆ O (v k)) ∧
          (γ.trans δ) (s 0) = x ∧
          (γ.trans δ) (s (Fin.last (n + m))) = z := by
  let leftHalf : I → I := fun a ↦
    ⟨(a : ℝ) / 2, by
      constructor <;> nlinarith [a.2.1, a.2.2]⟩
  let rightHalf : I → I := fun a ↦
    ⟨((a : ℝ) + 1) / 2, by
      constructor <;> nlinarith [a.2.1, a.2.2]⟩
  let s : Fin (n + m + 1) → I := fun k ↦
    if hk : k.1 < n then
      leftHalf (t ⟨k.1, Nat.lt_succ_of_lt hk⟩)
    else
      rightHalf (t' ⟨k.1 - n, by omega⟩)
  let v : Fin (n + m) → TopologicalSpace.IsOpenCover.Index O := fun k ↦
    if hk : k.1 < n then
      u ⟨k.1, hk⟩
    else
      u' ⟨k.1 - n, by omega⟩
  have hposn : 0 < n := Nat.pos_of_ne_zero hn
  have hs0 : s 0 = 0 := by
    -- The glued tuple starts with the left subdivision point `t 0 = 0`.
    ext
    simp [s, leftHalf, ht0, hposn]
  have hs1 : s (Fin.last (n + m)) = 1 := by
    -- The glued tuple ends with the right subdivision point `t' (last) = 1`.
    have hnot : ¬ (Fin.last (n + m)).1 < n := by
      simp [Fin.last]
    have hlast :
        (⟨(Fin.last (n + m)).1 - n, by omega⟩ : Fin (m + 1)) = Fin.last m := by
      ext
      simp [Fin.last]
    have hsLast :
        s (Fin.last (n + m)) =
          rightHalf (t' ⟨(Fin.last (n + m)).1 - n, by omega⟩) := by
      simp [s]
    rw [hsLast, hlast, ht'1]
    ext
    simp [rightHalf]
  have hsmono : Monotone s := by
    intro a b hab
    change ((s a : I) : ℝ) ≤ ((s b : I) : ℝ)
    by_cases ha : a.1 < n
    · by_cases hb : b.1 < n
      · -- Both breakpoints lie on the left half, so monotonicity comes from `t`.
        let ia : Fin (n + 1) := ⟨a.1, Nat.lt_succ_of_lt ha⟩
        let ib : Fin (n + 1) := ⟨b.1, Nat.lt_succ_of_lt hb⟩
        have hit : t ia ≤ t ib := by
          exact htmono (by simpa [ia, ib] using hab)
        have hit' : ((t ia : I) : ℝ) ≤ ((t ib : I) : ℝ) := hit
        have hscaled : (((t ia : I) : ℝ) / 2) ≤ (((t ib : I) : ℝ) / 2) := by
          nlinarith
        simpa [s, ha, hb, leftHalf, ia, ib] using hscaled
      · -- A left-half breakpoint is always at most the midpoint, while a right-half breakpoint is
        -- always at least the midpoint.
        have hleft : ((s a : I) : ℝ) ≤ 1 / 2 := by
          let ia : Fin (n + 1) := ⟨a.1, Nat.lt_succ_of_lt ha⟩
          have hscaled : (((t ia : I) : ℝ) / 2) ≤ 1 / 2 := by
            nlinarith [(t ia).2.2]
          simpa [s, ha, leftHalf, ia] using hscaled
        have hright : (1 / 2 : ℝ) ≤ ((s b : I) : ℝ) := by
          let jb : Fin (m + 1) := ⟨b.1 - n, by omega⟩
          have hscaled : (1 / 2 : ℝ) ≤ ((((t' jb : I) : ℝ) + 1) / 2) := by
            nlinarith [(t' jb).2.1]
          simpa [s, hb, rightHalf, jb] using hscaled
        nlinarith
    · -- Once the glued tuple has crossed the midpoint, monotonicity comes from `t'`.
      have hb' : ¬ b.1 < n := by
        omega
      let ia : Fin (m + 1) := ⟨a.1 - n, by omega⟩
      let ib : Fin (m + 1) := ⟨b.1 - n, by omega⟩
      have habNat : a.1 ≤ b.1 := hab
      have habSub : a.1 - n ≤ b.1 - n := Nat.sub_le_sub_right habNat n
      have hit : t' ia ≤ t' ib := by
        exact ht'mono (by simpa [ia, ib] using habSub)
      have hit' : ((t' ia : I) : ℝ) ≤ ((t' ib : I) : ℝ) := hit
      have hscaled : ((((t' ia : I) : ℝ) + 1) / 2) ≤ ((((t' ib : I) : ℝ) + 1) / 2) := by
        nlinarith
      simpa [s, ha, hb', rightHalf, ia, ib] using hscaled
  have hv :
      ∀ k : Fin (n + m),
        Set.range (((γ.trans δ).subpath (s k.castSucc) (s k.succ))) ⊆ O (v k) := by
    intro k
    by_cases hk : k.1 < n
    · let kLeft : Fin n := ⟨k.1, hk⟩
      have hsCast :
          s k.castSucc = leftHalf (t kLeft.castSucc) := by
        simpa [s, kLeft] using
          (show s k.castSucc = leftHalf (t ⟨k.1, Nat.lt_succ_of_lt hk⟩) by
            simp [s, hk])
      have hsSucc :
          s k.succ = leftHalf (t kLeft.succ) := by
        by_cases hkSuccNat : k.1 + 1 < n
        · simpa [s, kLeft] using
            (show s k.succ = leftHalf (t ⟨k.1 + 1, Nat.lt_succ_of_lt hkSuccNat⟩) by
              simp [s, hkSuccNat])
        · have hkEq : k.1 + 1 = n := by omega
          have hkLast : kLeft.succ = Fin.last n := by
            ext
            simp [kLeft, hkEq, Fin.last]
          rw [show s k.succ = rightHalf (t' 0) by
            simp [s, hkEq]]
          rw [hkLast, ht1, ht'0]
          ext
          simp [leftHalf, rightHalf]
      have ha : ((s k.castSucc : I) : ℝ) ≤ 1 / 2 := by
        have hscaled : (((t kLeft.castSucc : I) : ℝ) / 2) ≤ 1 / 2 := by
          nlinarith [(t kLeft.castSucc).2.2]
        simpa [hsCast, leftHalf] using hscaled
      have hb : ((s k.succ : I) : ℝ) ≤ 1 / 2 := by
        have hscaled : (((t kLeft.succ : I) : ℝ) / 2) ≤ 1 / 2 := by
          nlinarith [(t kLeft.succ).2.2]
        simpa [hsSucc, leftHalf] using hscaled
      have hstart :
          (⟨2 * s k.castSucc,
              (mul_pos_mem_iff zero_lt_two).2 ⟨(s k.castSucc).2.1, ha⟩⟩ : I) =
            t kLeft.castSucc := by
        ext
        simp [hsCast, leftHalf]
        ring
      have hend :
          (⟨2 * s k.succ,
              (mul_pos_mem_iff zero_lt_two).2 ⟨(s k.succ).2.1, hb⟩⟩ : I) =
            t kLeft.succ := by
        ext
        simp [hsSucc, leftHalf]
        ring
      have hsegment :
          Set.range
              (γ.subpath
                ⟨2 * s k.castSucc,
                  (mul_pos_mem_iff zero_lt_two).2 ⟨(s k.castSucc).2.1, ha⟩⟩
                ⟨2 * s k.succ,
                  (mul_pos_mem_iff zero_lt_two).2 ⟨(s k.succ).2.1, hb⟩⟩) ⊆
            O (u kLeft) := by
        simpa [hstart, hend] using hu kLeft
      -- The left block of the glued tuple is just the left subdivision scaled into `[0, 1 / 2]`.
      simpa [v, hk, kLeft] using
        trans_subpath_left_range_subset γ δ (s k.castSucc) (s k.succ) ha hb hsegment
    · let kRight : Fin m := ⟨k.1 - n, by omega⟩
      have hsCast :
          s k.castSucc = rightHalf (t' kRight.castSucc) := by
        simpa [s, kRight] using
          (show s k.castSucc = rightHalf (t' ⟨k.1 - n, by omega⟩) by
            simp [s, hk])
      have hsSucc :
          s k.succ = rightHalf (t' kRight.succ) := by
        have hkSuccNat : ¬ k.1 + 1 < n := by
          omega
        have hkRightSucc :
            (⟨k.1 + 1 - n, by omega⟩ : Fin (m + 1)) = kRight.succ := by
          ext
          simp [kRight]
          omega
        have hsSuccRaw :
            s k.succ = rightHalf (t' ⟨k.1 + 1 - n, by omega⟩) := by
          simp [s, hkSuccNat]
        simpa [hkRightSucc] using hsSuccRaw
      have ha : (1 / 2 : ℝ) ≤ ((s k.castSucc : I) : ℝ) := by
        have hscaled : (1 / 2 : ℝ) ≤ ((((t' kRight.castSucc : I) : ℝ) + 1) / 2) := by
          nlinarith [(t' kRight.castSucc).2.1]
        simpa [hsCast, rightHalf] using hscaled
      have hb : (1 / 2 : ℝ) ≤ ((s k.succ : I) : ℝ) := by
        have hscaled : (1 / 2 : ℝ) ≤ ((((t' kRight.succ : I) : ℝ) + 1) / 2) := by
          nlinarith [(t' kRight.succ).2.1]
        simpa [hsSucc, rightHalf] using hscaled
      have hstart :
          (⟨2 * s k.castSucc - 1,
              unitInterval.two_mul_sub_one_mem_iff.2 ⟨ha, (s k.castSucc).2.2⟩⟩ : I) =
            t' kRight.castSucc := by
        ext
        simp [hsCast, rightHalf]
        ring
      have hend :
          (⟨2 * s k.succ - 1,
              unitInterval.two_mul_sub_one_mem_iff.2 ⟨hb, (s k.succ).2.2⟩⟩ : I) =
            t' kRight.succ := by
        ext
        simp [hsSucc, rightHalf]
        ring
      have hsegment :
          Set.range
              (δ.subpath
                ⟨2 * s k.castSucc - 1,
                  unitInterval.two_mul_sub_one_mem_iff.2 ⟨ha, (s k.castSucc).2.2⟩⟩
                ⟨2 * s k.succ - 1,
                  unitInterval.two_mul_sub_one_mem_iff.2 ⟨hb, (s k.succ).2.2⟩⟩) ⊆
            O (u' kRight) := by
        simpa [hstart, hend] using hu' kRight
      -- The right block of the glued tuple is the right subdivision rescaled from `[0, 1]` to
      -- `[1 / 2, 1]`.
      simpa [v, hk, kRight] using
        trans_subpath_right_range_subset γ δ (s k.castSucc) (s k.succ) ha hb hsegment
  have hsx : (γ.trans δ) (s 0) = x := by
    -- The glued subdivision starts at the source of `γ.trans δ`.
    rw [hs0]
    simp
  have hsz : (γ.trans δ) (s (Fin.last (n + m))) = z := by
    -- The glued subdivision ends at the target of `γ.trans δ`.
    rw [hs1]
    simp
  exact ⟨s, hs0, hs1, hsmono, v, hv, hsx, hsz⟩

/-- Explicit subordinate subdivisions of two composable paths glue to an
explicit subdivision of the concatenated path whose normalized composite is the composite of the
two normalized subdivision morphisms. -/
theorem subdivision_morphism_trans_of_concatenated_subdivisions
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y z : X} (γ : Path x y) (δ : Path y z)
    {n m : ℕ}
    (t : Fin (n + 1) → I)
    (hn : n ≠ 0)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1)
    (htmono : Monotone t)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (hx : γ (t 0) = x)
    (hy : γ (t (Fin.last n)) = y)
    (t' : Fin (m + 1) → I)
    (hm : m ≠ 0)
    (ht'0 : t' 0 = 0)
    (ht'1 : t' (Fin.last m) = 1)
    (ht'mono : Monotone t')
    (u' : Fin m → TopologicalSpace.IsOpenCover.Index O)
    (hu' : ∀ k : Fin m, Set.range (δ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k))
    (hy' : δ (t' 0) = y)
    (hz : δ (t' (Fin.last m)) = z) :
    ∃ N : ℕ,
      ∃ s : Fin (N + 1) → I,
        ∃ _hN : N ≠ 0,
          ∃ _hs0 : s 0 = 0,
            ∃ _hs1 : s (Fin.last N) = 1,
              ∃ _hsmono : Monotone s,
        ∃ v : Fin N → TopologicalSpace.IsOpenCover.Index O,
          ∃ hv :
            ∀ k : Fin N,
              Set.range (((γ.trans δ).subpath (s k.castSucc) (s k.succ))) ⊆ O (v k),
            ∃ hsx : (γ.trans δ) (s 0) = x,
              ∃ hsz : (γ.trans δ) (s (Fin.last N)) = z,
                normalized_subdivision_morphism O hO hinter S (γ.trans δ) s v hv hsx hsz =
                  normalized_subdivision_morphism O hO hinter S γ t u hu hx hy ≫
                    normalized_subdivision_morphism O hO hinter S δ t' u' hu' hy' hz := by
  refine
    ⟨n + m,
      midpoint_glued_points t t',
      by omega,
      midpoint_glued_points_zero t t' hn ht0,
      midpoint_glued_points_last t t' ht'1,
      midpoint_glued_points_monotone t t' htmono ht'mono,
      midpoint_glued_labels u u',
      midpoint_glued_subordinate γ δ t ht1 u hu t' ht'0 u' hu',
      midpoint_glued_source_eq γ δ t t' hn ht0,
      midpoint_glued_target_eq γ δ t t' ht'1,
      midpoint_split_morphism_comparison
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (δ := δ)
        (t := t)
        (hn := hn)
        (ht0 := ht0)
        (ht1 := ht1)
        (htmono := htmono)
        (u := u)
        (hu := hu)
        (hx := hx)
        (hy := hy)
        (t' := t')
        (hm := hm)
        (ht'0 := ht'0)
        (ht'1 := ht'1)
        (ht'mono := ht'mono)
        (u' := u')
        (hu' := hu')
        (hy' := hy')
        (hz := hz)⟩

/-- Inside one cover member, chosen-subdivision composites respect
concatenation. -/
theorem chosen_subdivision_morphism_trans_in_cover
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {i : TopologicalSpace.IsOpenCover.Index O}
    {x y z : O i} (γ : Path x y) (δ : Path y z) :
    chosen_subdivision_morphism O hO hinter S
        ((γ.trans δ).map (show Continuous ((↑) : O i → X) by continuity)) =
      chosen_subdivision_morphism O hO hinter S
        (γ.map (show Continuous ((↑) : O i → X) by continuity)) ≫
      chosen_subdivision_morphism O hO hinter S
        (δ.map (show Continuous ((↑) : O i → X) by continuity)) := by
  have hγ :
      chosen_subdivision_morphism O hO hinter S
          (γ.map (show Continuous ((↑) : O i → X) by continuity)) =
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
          (show (x : X) ∈ O i by exact x.property)) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) ≫
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
          (show (y : X) ∈ O i by exact y.property)).symm := by
    -- Rewrite the first local path by the cocone leg on the fixed cover member.
    simpa using
      chosen_subdivision_morphism_eq_cover_leg_map
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (i := i)
        (x := x)
        (y := y)
        (γ := γ)
  have hδ :
      chosen_subdivision_morphism O hO hinter S
          (δ.map (show Continuous ((↑) : O i → X) by continuity)) =
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
          (show (y : X) ∈ O i by exact y.property)) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦δ⟧) ≫
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := z)
          (show (z : X) ∈ O i by exact z.property)).symm := by
    -- The same cover-leg description holds for the second local path.
    simpa using
      chosen_subdivision_morphism_eq_cover_leg_map
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (i := i)
        (x := y)
        (y := z)
        (γ := δ)
  have hγδ :
      chosen_subdivision_morphism O hO hinter S
          ((γ.trans δ).map (show Continuous ((↑) : O i → X) by continuity)) =
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
          (show (x : X) ∈ O i by exact x.property)) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ.trans δ⟧) ≫
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := z)
          (show (z : X) ∈ O i by exact z.property)).symm := by
    -- Apply the same normalization to the concatenated path.
    simpa using
      chosen_subdivision_morphism_eq_cover_leg_map
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (i := i)
        (x := x)
        (y := z)
        (γ := γ.trans δ)
  have hmap :
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ.trans δ⟧) =
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦δ⟧) := by
    have hpath :
        FundamentalGroupoid.fromPath ⟦γ.trans δ⟧ =
          FundamentalGroupoid.fromPath ⟦γ⟧ ≫ FundamentalGroupoid.fromPath ⟦δ⟧ := by
      -- Composition in the local fundamental groupoid is represented by path concatenation.
      rw [FundamentalGroupoid.comp_eq]
      simp [FundamentalGroupoid.fromPath, ← Path.Homotopic.Quotient.mk_trans]
    -- Convert the concatenated local path class to a composite in `Π(O i)` and then use
    -- functoriality of the cocone leg.
    calc
      (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ.trans δ⟧) =
        (S.ι.app i).map
          (FundamentalGroupoid.fromPath ⟦γ⟧ ≫ FundamentalGroupoid.fromPath ⟦δ⟧) := by
            exact congrArg (fun f ↦ (S.ι.app i).map f) hpath
      _ =
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦δ⟧) := by
            erw [Functor.map_comp]
  -- Replace each chosen subdivision by its local cocone-leg description, then cancel the shared
  -- midpoint transport.
  calc
    chosen_subdivision_morphism O hO hinter S
        ((γ.trans δ).map (show Continuous ((↑) : O i → X) by continuity)) =
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
        (show (x : X) ∈ O i by exact x.property)) ≫
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ.trans δ⟧) ≫
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := z)
        (show (z : X) ∈ O i by exact z.property)).symm := hγδ
    _ =
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
        (show (x : X) ∈ O i by exact x.property)) ≫
        ((S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦δ⟧)) ≫
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := z)
        (show (z : X) ∈ O i by exact z.property)).symm := by
      exact
        congrArg
          (fun f ↦
            eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
              (show (x : X) ∈ O i by exact x.property)) ≫
              f ≫
            eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := z)
              (show (z : X) ∈ O i by exact z.property)).symm)
          hmap
    _ =
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
        (show (x : X) ∈ O i by exact x.property)) ≫
        (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦δ⟧) ≫
      eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := z)
        (show (z : X) ∈ O i by exact z.property)).symm := by
      simp [Category.assoc]
    _ =
      (eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := x)
          (show (x : X) ∈ O i by exact x.property)) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦γ⟧) ≫
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
          (show (y : X) ∈ O i by exact y.property)).symm) ≫
      (eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := y)
          (show (y : X) ∈ O i by exact y.property)) ≫
          (S.ι.app i).map (FundamentalGroupoid.fromPath ⟦δ⟧) ≫
        eqToHom (chosen_cover_object_eq_of_mem hO hinter S (i := i) (x := z)
          (show (z : X) ∈ O i by exact z.property)).symm) := by
      simp [Category.assoc]
    _ =
      chosen_subdivision_morphism O hO hinter S
          (γ.map (show Continuous ((↑) : O i → X) by continuity)) ≫
        chosen_subdivision_morphism O hO hinter S
          (δ.map (show Continuous ((↑) : O i → X) by continuity)) := by
      simpa [Category.assoc] using
        congrArg₂
          (fun f g ↦ f ≫ g)
          hγ.symm
          hδ.symm
