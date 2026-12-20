/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtremeRay
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual geometry of a capped-simplex row

The dual polyhedron consists of a scalar `u` and nonnegative coordinates `w_j`
satisfying `u - w_j ≤ c_j`. Its vertices occur at the cost breakpoints
`u = c_k` with `w_j = max (c_k - c_j) 0`. The extreme rays of the
recession cone are represented by the all-ones direction, the negative
`u)-axis direction, and the positive coordinate directions in `w`.
-/

public section

namespace CappedSimplexLP

variable {n : ℕ}

/-- The dual polyhedron of a capped-simplex minimization row with costs `ci` consists of
pairs `(u, w)` with `w_j ≥ 0` and `u - w_j ≤ ci j` for every coordinate `j`. -/
@[expose] def dualPolyhedron
    (ci : Fin n → ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {uw |
    (∀ j, 0 ≤ uw.2 j) ∧
      ∀ j, uw.1 - uw.2 j ≤ ci j}

/-- Membership in `dualPolyhedron ci` is exactly nonnegativity of
the `w`-coordinates together with the inequalities `u - w_j ≤ c_j`. -/
theorem mem_dualPolyhedron_iff
    {ci : Fin n → ℝ}
    {uw : ℝ × (Fin n → ℝ)} :
    uw ∈ dualPolyhedron ci ↔
      (∀ j, 0 ≤ uw.2 j) ∧
        ∀ j, uw.1 - uw.2 j ≤ ci j :=
  Iff.rfl

/-- The dual breakpoint indexed by `k` has head `ci k` and tail `max (ci k - ci j) 0` at `j`. -/
@[expose] def dualVertex
    (ci : Fin n → ℝ)
    (k : Fin n) : ℝ × (Fin n → ℝ) :=
  (ci k, fun j ↦ max (ci k - ci j) 0)

/-- The all-ones covering direction `(1, 1, ..., 1)` of the dual recession cone. -/
@[expose] def coveringRay :
    ℝ × (Fin n → ℝ) :=
  (1, fun _ ↦ (1 : ℝ))

/-- The negative-head direction `(-1, 0, ..., 0)` of the dual recession cone. -/
@[expose] def negativeHeadRay :
    ℝ × (Fin n → ℝ) :=
  (-1, fun _ ↦ (0 : ℝ))

/-- The direction `(0, e^k)` of the dual recession cone has a unit entry at tail coordinate `k`. -/
@[expose] def coordinateRay
    (k : Fin n) : ℝ × (Fin n → ℝ) :=
  (0, fun j ↦ if j = k then (1 : ℝ) else 0)

/-- A positive weighted sum of two nonnegative reals vanishes only when
both summands vanish. -/
private lemma positive_weighted_sum_eq_zero_of_nonneg
    {μ₁ μ₂ a b : ℝ}
    (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂)
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hsum : μ₁ * a + μ₂ * b = 0) :
    a = 0 ∧ b = 0 := by
  -- Nonnegative summands can add up to zero only if both are already zero.
  have hμ₁a_nonneg : 0 ≤ μ₁ * a :=
    mul_nonneg (le_of_lt hμ₁) ha
  have hμ₂b_nonneg : 0 ≤ μ₂ * b :=
    mul_nonneg (le_of_lt hμ₂) hb
  have hμ₁a_zero : μ₁ * a = 0 := by
    linarith
  have hμ₂b_zero : μ₂ * b = 0 := by
    linarith
  constructor
  · exact (mul_eq_zero.mp hμ₁a_zero).resolve_left hμ₁.ne'
  · exact (mul_eq_zero.mp hμ₂b_zero).resolve_left hμ₂.ne'

/-- Every point is the midpoint of its symmetric perturbation pair. -/
private lemma mem_openSegment_of_symmetric_perturbation
    (x d : ℝ × (Fin n → ℝ)) :
    x ∈ openSegment ℝ (x + d) (x - d) := by
  -- The midpoint parameter `1 / 2` recovers the original point from symmetric endpoints.
  rw [openSegment_eq_image_lineMap]
  refine ⟨(1 / 2 : ℝ), by constructor <;> norm_num, ?_⟩
  ext i <;> simp [AffineMap.lineMap_apply_module] <;> ring

/-- Each candidate point indexed by `k` belongs to the dual polyhedron. -/
lemma dualVertex_mem_dualPolyhedron
    (ci : Fin n → ℝ)
    (k : Fin n) :
    dualVertex ci k ∈
      dualPolyhedron ci := by
  -- The candidate has nonnegative `w`-coordinates and satisfies `u - w_j ≤ c_j` coordinatewise.
  rw [mem_dualPolyhedron_iff]
  constructor
  · intro j
    simp [dualVertex]
  · intro j
    by_cases hkj : ci k - ci j ≤ 0
    · have hmax : max (ci k - ci j) 0 = 0 := max_eq_right hkj
      simp [dualVertex, hmax]
      linarith
    · have hnonneg : 0 ≤ ci k - ci j := le_of_not_ge hkj
      have hmax : max (ci k - ci j) 0 = ci k - ci j := max_eq_left hnonneg
      simp [dualVertex, hmax]

/-- The recession cone of the dual polyhedron is exactly the homogeneous
system `w_j ≥ 0` and `u ≤ w_j` for every `j`. -/
lemma mem_recessionCone_dualPolyhedron_iff
    (ci : Fin n → ℝ)
    {r : ℝ × (Fin n → ℝ)} :
    r ∈ recessionCone ℝ (dualPolyhedron ci) ↔
      (∀ j, 0 ≤ r.2 j) ∧ ∀ j, r.1 ≤ r.2 j := by
  constructor
  · intro hr
    rw [mem_recessionCone_iff] at hr
    constructor
    · intro j
      -- Translate the active candidate point at `j` and read off the `w_j` nonnegativity.
      have htranslate :=
        hr (dualVertex_mem_dualPolyhedron ci j) 1 zero_le_one
      rw [mem_dualPolyhedron_iff] at htranslate
      simpa [dualVertex] using (htranslate.1 j)
    · intro j
      -- The same active candidate point makes the `j`th inequality tight, so translation yields
      -- the homogeneous inequality `r.1 ≤ r.2 j`.
      have htranslate :=
        hr (dualVertex_mem_dualPolyhedron ci j) 1 zero_le_one
      rw [mem_dualPolyhedron_iff] at htranslate
      have hj := htranslate.2 j
      simpa [dualVertex] using hj
  · rintro ⟨hrNonneg, hrBound⟩
    rw [mem_recessionCone_iff]
    intro q hq a ha
    rw [mem_dualPolyhedron_iff] at hq ⊢
    constructor
    · intro j
      -- Nonnegative translations preserve the nonnegative `w`-coordinates.
      simpa [Pi.add_apply, Pi.smul_apply, mul_comm] using
        add_nonneg (hq.1 j) (mul_nonneg ha (hrNonneg j))
    · intro j
      -- The defining inequalities gain the nonpositive increment `a * (r.1 - r.2 j)`.
      have hdir : a * (r.1 - r.2 j) ≤ 0 := by
        have hdiff : r.1 - r.2 j ≤ 0 := sub_nonpos.mpr (hrBound j)
        exact mul_nonpos_of_nonneg_of_nonpos ha hdiff
      have htranslated :
          q.1 + a * r.1 - (q.2 j + a * r.2 j) ≤ ci j := by
        linarith [hq.2 j, hdir]
      simpa [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
        mul_comm, mul_left_comm, mul_assoc] using htranslated

/-- An extreme point of the dual polyhedron has no slack above the
canonical profile `w_j = max (u - c_j) 0`. -/
private lemma tail_eq_profile_of_mem_extremePoints
    (ci : Fin n → ℝ)
    {q : ℝ × (Fin n → ℝ)}
    (hq : q ∈ (dualPolyhedron ci).extremePoints ℝ) :
    ∀ j, q.2 j = max (q.1 - ci j) 0 := by
  rcases (mem_extremePoints_iff_left.mp hq) with ⟨hqPoly, hqExtreme⟩
  intro j
  have hprofile_le : max (q.1 - ci j) 0 ≤ q.2 j := by
    refine max_le_iff.mpr ⟨?_, hqPoly.1 j⟩
    linarith [hqPoly.2 j]
  by_contra hneq
  have hneq' : max (q.1 - ci j) 0 ≠ q.2 j := by
    intro hEq
    exact hneq hEq.symm
  have hstrict : max (q.1 - ci j) 0 < q.2 j := lt_of_le_of_ne hprofile_le hneq'
  let δ : ℝ := (q.2 j - max (q.1 - ci j) 0) / 2
  let d : ℝ × (Fin n → ℝ) := (0, fun l ↦ if l = j then δ else 0)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hδ_le_coord : δ ≤ q.2 j := by
    have hmax_nonneg : 0 ≤ max (q.1 - ci j) 0 := le_max_right _ _
    dsimp [δ]
    linarith
  have hyMem : q + d ∈ dualPolyhedron ci := by
    rw [mem_dualPolyhedron_iff]
    constructor
    · intro l
      by_cases hlj : l = j
      · simpa [d, hlj] using add_nonneg (hqPoly.1 j) hδ_nonneg
      · simpa [d, hlj] using hqPoly.1 l
    · intro l
      by_cases hlj : l = j
      · have hbound : q.1 - (q.2 j + δ) ≤ q.1 - q.2 j := by
          linarith
        simpa [d, hlj] using le_trans hbound (hqPoly.2 j)
      · simpa [d, hlj] using hqPoly.2 l
  have hzMem : q - d ∈ dualPolyhedron ci := by
    rw [mem_dualPolyhedron_iff]
    constructor
    · intro l
      by_cases hlj : l = j
      · simpa [d, hlj] using sub_nonneg.mpr hδ_le_coord
      · simpa [d, hlj] using hqPoly.1 l
    · intro l
      by_cases hlj : l = j
      · have hδ_le_slack : δ ≤ q.2 j - max (q.1 - ci j) 0 := by
          dsimp [δ]
          linarith
        have hbound_to_max : q.1 - (q.2 j - δ) ≤ q.1 - max (q.1 - ci j) 0 := by
          linarith
        have hmax_bound : q.1 - max (q.1 - ci j) 0 ≤ ci j := by
          by_cases hcase : q.1 - ci j ≤ 0
          · have hmax : max (q.1 - ci j) 0 = 0 := max_eq_right hcase
            rw [hmax]
            linarith
          · have hnonneg : 0 ≤ q.1 - ci j := le_of_not_ge hcase
            have hmax : max (q.1 - ci j) 0 = q.1 - ci j := max_eq_left hnonneg
            rw [hmax]
            linarith
        simpa [d, hlj] using le_trans hbound_to_max hmax_bound
      · simpa [d, hlj] using hqPoly.2 l
  have hyEq : q + d = q :=
    hqExtreme (q + d) hyMem (q - d) hzMem (mem_openSegment_of_symmetric_perturbation q d)
  have hcoordEq : q.2 j + δ = q.2 j := by
    simpa [d] using congrArg (fun p ↦ p.2 j) hyEq
  linarith

/-- Once `n > 0`, the head coordinate of an extreme point of the dual
polyhedron must equal one of the finitely many costs `c_j`. -/
private lemma head_eq_cost_of_mem_extremePoints
    (ci : Fin n → ℝ)
    (hn : 0 < n)
    {q : ℝ × (Fin n → ℝ)}
    (hq : q ∈ (dualPolyhedron ci).extremePoints ℝ) :
    ∃ k : Fin n, q.1 = ci k := by
  classical
  rcases (mem_extremePoints_iff_left.mp hq) with ⟨hqPoly, hqExtreme⟩
  have hprofile := tail_eq_profile_of_mem_extremePoints ci hq
  by_contra hnone
  have hallNe : ∀ j : Fin n, q.1 ≠ ci j := by
    intro j hEq
    exact hnone ⟨j, hEq⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k0, hk0Min⟩ := Finite.exists_min (fun j : Fin n ↦ |q.1 - ci j|)
  have hgap_pos : 0 < |q.1 - ci k0| := by
    exact abs_pos.mpr (sub_ne_zero.mpr (hallNe k0))
  let ε : ℝ := |q.1 - ci k0| / 2
  let d : ℝ × (Fin n → ℝ) := (ε, fun j ↦ if ci j < q.1 then ε else 0)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have hε_lt_abs : ∀ j : Fin n, ε < |q.1 - ci j| := by
    intro j
    dsimp [ε]
    linarith [hk0Min j, hgap_pos]
  have hyMem : q + d ∈ dualPolyhedron ci := by
    rw [mem_dualPolyhedron_iff]
    constructor
    · intro j
      by_cases hj : ci j < q.1
      · simpa [d, hj] using add_nonneg (hqPoly.1 j) (le_of_lt hε_pos)
      · have hqj_zero : q.2 j = 0 := by
          have hcase : q.1 - ci j ≤ 0 := by
            exact sub_nonpos.mpr (le_of_not_gt hj)
          simp [hprofile j, max_eq_right hcase]
        simp [d, hj, hqj_zero]
    · intro j
      by_cases hj : ci j < q.1
      · simpa [d, hj, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hqPoly.2 j
      · have hji : q.1 < ci j := by
          have hneq : q.1 ≠ ci j := hallNe j
          exact lt_of_le_of_ne (le_of_not_gt hj) hneq
        have hqj_zero : q.2 j = 0 := by
          have hcase : q.1 - ci j ≤ 0 := by linarith
          simp [hprofile j, max_eq_right hcase]
        have hε_lt_gap : ε < ci j - q.1 := by
          have habs : |q.1 - ci j| = ci j - q.1 := by
            have hneg : q.1 - ci j < 0 := by linarith
            calc
              |q.1 - ci j| = -(q.1 - ci j) := abs_of_neg hneg
              _ = ci j - q.1 := by ring
          have hεlt := hε_lt_abs j
          rw [habs] at hεlt
          exact hεlt
        have hsum_lt : q.1 + ε < ci j := by
          linarith
        have hsum_le : q.1 + ε ≤ ci j := le_of_lt hsum_lt
        simpa [d, hj, hqj_zero] using hsum_le
  have hzMem : q - d ∈ dualPolyhedron ci := by
    rw [mem_dualPolyhedron_iff]
    constructor
    · intro j
      by_cases hj : ci j < q.1
      · have hgap : ε < q.1 - ci j := by
          have hnonneg : 0 ≤ q.1 - ci j := by linarith
          have habs : |q.1 - ci j| = q.1 - ci j := by
            exact abs_of_nonneg hnonneg
          have hεlt := hε_lt_abs j
          rw [habs] at hεlt
          exact hεlt
        have hqj : q.2 j = q.1 - ci j := by
          have hnonneg : 0 ≤ q.1 - ci j := by linarith
          simp [hprofile j, max_eq_left hnonneg]
        have hnonneg : 0 ≤ q.2 j - ε := by
          rw [hqj]
          linarith
        simpa [d, hj] using hnonneg
      · simpa [d, hj] using hqPoly.1 j
    · intro j
      by_cases hj : ci j < q.1
      · simpa [d, hj, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hqPoly.2 j
      · have hji : q.1 < ci j := by
          have hneq : q.1 ≠ ci j := hallNe j
          exact lt_of_le_of_ne (le_of_not_gt hj) hneq
        have hqj_zero : q.2 j = 0 := by
          have hcase : q.1 - ci j ≤ 0 := by linarith
          simp [hprofile j, max_eq_right hcase]
        have hsum_lt : q.1 - ε < ci j := by
          linarith [hε_pos, hji]
        have hsum_le : q.1 - ε ≤ ci j := le_of_lt hsum_lt
        simpa [d, hj, hqj_zero] using hsum_le
  -- instead of searching for an active zero coordinate, perturb the head
  -- coordinate by a half-minimum gap while preserving the sign pattern of the max-profile.
  have hyEq : q + d = q :=
    hqExtreme (q + d) hyMem (q - d) hzMem (mem_openSegment_of_symmetric_perturbation q d)
  have hheadEq : q.1 + ε = q.1 := by
    simpa [d] using congrArg Prod.fst hyEq
  linarith

/-- The extreme points of
`Q_i = {(u_i,w_i) ∈ ℝ × ℝ_+^n | u_i - w_{ij} ≤ c_{ij}}` are exactly the `n` points indexed by
`k`, namely `(c_{ik}, ((c_{ik} - c_{ij})^+)_j)`. -/
theorem mem_extremePoints_dualPolyhedron_iff
    (ci : Fin n → ℝ)
    (q : ℝ × (Fin n → ℝ)) :
    q ∈ (dualPolyhedron ci).extremePoints ℝ ↔
      ∃ k : Fin n,
        q = dualVertex ci k := by
  by_cases hn0 : n = 0
  · subst hn0
    constructor
    · intro hq
      rcases (mem_extremePoints_iff_left.mp hq) with ⟨hqPoly, hqExtreme⟩
      let d : ℝ × (Fin 0 → ℝ) := (1, 0)
      have hyMem : q + d ∈ dualPolyhedron ci := by
        rw [mem_dualPolyhedron_iff]
        constructor <;> intro j <;> exact Fin.elim0 j
      have hzMem : q - d ∈ dualPolyhedron ci := by
        rw [mem_dualPolyhedron_iff]
        constructor <;> intro j <;> exact Fin.elim0 j
      have hyEq : q + d = q :=
        hqExtreme (q + d) hyMem (q - d) hzMem (mem_openSegment_of_symmetric_perturbation q d)
      have hheadEq : q.1 + 1 = q.1 := by
        simpa [d] using congrArg Prod.fst hyEq
      linarith
    · rintro ⟨k, _⟩
      exact Fin.elim0 k
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    constructor
    · intro hq
      obtain ⟨k, hk⟩ := head_eq_cost_of_mem_extremePoints ci hn hq
      have hprofile := tail_eq_profile_of_mem_extremePoints ci hq
      refine ⟨k, ?_⟩
      ext j <;> simp [dualVertex, hk, hprofile]
    · rintro ⟨k, rfl⟩
      rw [mem_extremePoints_iff_left]
      constructor
      · exact dualVertex_mem_dualPolyhedron ci k
      · intro y hy z hz hseg
        rw [mem_dualPolyhedron_iff] at hy hz
        rw [openSegment_eq_image_lineMap] at hseg
        rcases hseg with ⟨a, ha, hline⟩
        have hleft_pos : 0 < 1 - a := by
          linarith [ha.2]
        have hkCoord :
            (1 - a) * y.2 k + a * z.2 k = 0 := by
          simpa [AffineMap.lineMap_apply_module,
            dualVertex] using
            congrArg (fun p ↦ p.2 k) hline
        have hkZero := positive_weighted_sum_eq_zero_of_nonneg
          hleft_pos ha.1 (hy.1 k) (hz.1 k) hkCoord
        have hyk_zero : y.2 k = 0 := hkZero.1
        have hzk_zero : z.2 k = 0 := hkZero.2
        have hyHeadLe : y.1 ≤ ci k := by
          simpa [hyk_zero] using hy.2 k
        have hzHeadLe : z.1 ≤ ci k := by
          simpa [hzk_zero] using hz.2 k
        have hheadCoord :
            (1 - a) * (ci k - y.1) + a * (ci k - z.1) = 0 := by
          have hhead :
              (1 - a) * y.1 + a * z.1 = ci k := by
            simpa [AffineMap.lineMap_apply_module,
              dualVertex] using
              congrArg Prod.fst hline
          linarith
        have hheadZero := positive_weighted_sum_eq_zero_of_nonneg
          hleft_pos ha.1 (sub_nonneg.mpr hyHeadLe) (sub_nonneg.mpr hzHeadLe) hheadCoord
        have hyHeadEq : y.1 = ci k := by linarith
        have hzHeadEq : z.1 = ci k := by linarith
        refine Prod.ext hyHeadEq ?_
        funext j
        by_cases hkj : ci k ≤ ci j
        · have hcoord :
              (1 - a) * y.2 j + a * z.2 j = 0 := by
            have hmax : max (ci k - ci j) 0 = 0 := max_eq_right (sub_nonpos.mpr hkj)
            simpa [AffineMap.lineMap_apply_module,
              dualVertex, hmax] using
              congrArg (fun p ↦ p.2 j) hline
          have hzero := positive_weighted_sum_eq_zero_of_nonneg
            hleft_pos ha.1 (hy.1 j) (hz.1 j) hcoord
          simp [dualVertex,
            max_eq_right (sub_nonpos.mpr hkj), hzero.1]
        · have hkj' : ci j < ci k := by
            linarith
          have hySlackNonneg : 0 ≤ y.2 j - (ci k - ci j) := by
            linarith [hy.2 j, hyHeadEq]
          have hzSlackNonneg : 0 ≤ z.2 j - (ci k - ci j) := by
            linarith [hz.2 j, hzHeadEq]
          have hcoord :
              (1 - a) * (y.2 j - (ci k - ci j)) +
                a * (z.2 j - (ci k - ci j)) = 0 := by
            have hmax : max (ci k - ci j) 0 = ci k - ci j := max_eq_left (sub_nonneg.mpr hkj'.le)
            have hcoord' :
                (1 - a) * y.2 j + a * z.2 j = ci k - ci j := by
              simpa [AffineMap.lineMap_apply_module,
                dualVertex, hmax] using
                congrArg (fun p ↦ p.2 j) hline
            linarith
          have hzero := positive_weighted_sum_eq_zero_of_nonneg
            hleft_pos ha.1 hySlackNonneg hzSlackNonneg hcoord
          have hyj_eq : y.2 j = ci k - ci j := by linarith
          simp [dualVertex,
            max_eq_left (sub_nonneg.mpr hkj'.le), hyj_eq]

/-- An extreme ray of the dual polyhedron belongs to its recession cone. -/
private lemma dualExtremeRay_mem_recessionCone
    {ci : Fin n → ℝ}
    {r : ℝ × (Fin n → ℝ)}
    (hr : IsExtremeRayOfPolyhedron (dualPolyhedron ci) r) :
    r ∈ recessionCone ℝ (dualPolyhedron ci) :=
  (isExtremeRayOfPolyhedron_iff.mp hr).mem

/-- An extreme ray of the dual recession cone cannot admit a proper
conic decomposition into two distinct cone rays. -/
private lemma dualExtremeRay_not_properConicCombination
    {ci : Fin n → ℝ}
    {r : ℝ × (Fin n → ℝ)}
    (hr : r ≠ 0)
    (hExt : IsExtremeRayOfPolyhedron (dualPolyhedron ci) r) :
    ¬ ProperConicCombinationOfDistinctConeRays
      (recessionCone ℝ (dualPolyhedron ci)) r := by
  -- Apply the conic-combination criterion to the recession cone.
  have hr_mem := dualExtremeRay_mem_recessionCone hExt
  rw [isExtremeRayOfPolyhedron_iff] at hExt
  exact
    (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      ⟨recessionPointedCone ℝ (dualPolyhedron ci), rfl⟩
      hr_mem hr).1 hExt

/-- The covering candidate belongs to the recession cone of the dual
polyhedron. -/
lemma coveringRay_mem_recessionCone
    (ci : Fin n → ℝ) :
    coveringRay ∈
      recessionCone ℝ (dualPolyhedron ci) := by
  -- The common covering ray satisfies `w_j = 1` and `u = 1`, so every homogeneous inequality is
  -- tight.
  rw [mem_recessionCone_dualPolyhedron_iff]
  constructor <;> intro j <;>
    simp [coveringRay]

/-- The negative-`u` candidate belongs to the recession cone of the dual
polyhedron. -/
lemma negativeHeadRay_mem_recessionCone
    (ci : Fin n → ℝ) :
    negativeHeadRay ∈
      recessionCone ℝ (dualPolyhedron ci) := by
  -- The negative-`u` ray has vanishing `w`-coordinates and negative head, so `u ≤ w_j` is
  -- automatic.
  rw [mem_recessionCone_dualPolyhedron_iff]
  constructor <;> intro j <;>
    simp [negativeHeadRay]

/-- Each coordinate candidate belongs to the recession cone of the dual
polyhedron. -/
lemma coordinateRay_mem_recessionCone
    (ci : Fin n → ℝ)
    (k : Fin n) :
    coordinateRay k ∈
      recessionCone ℝ (dualPolyhedron ci) := by
  -- A coordinate ray has head `0` and one nonnegative unit tail entry, so it stays in the
  -- homogeneous system.
  rw [mem_recessionCone_dualPolyhedron_iff]
  constructor
  · intro j
    by_cases hj : j = k <;>
      simp [coordinateRay, hj]
  · intro j
    by_cases hj : j = k <;>
      simp [coordinateRay, hj]

/-- A nonzero head-zero direction cannot lie on the covering ray. -/
private lemma coveringRay_not_sameRay_of_head_zero
    {q : ℝ × (Fin n → ℝ)}
    (hq_ne : q ≠ 0)
    (hq0 : q.1 = 0) :
    ¬ SameRay ℝ q
      (coveringRay : ℝ × (Fin n → ℝ)) := by
  -- Any same-ray multiple of the covering ray has strictly matching first coordinate, so a
  -- head-zero vector would have to vanish.
  intro hsame
  have hcover_ne :
      (coveringRay : ℝ × (Fin n → ℝ)) ≠ 0 := by
    simp [coveringRay]
  rcases hsame.exists_nonneg_right hcover_ne with ⟨a, ha, hqeq⟩
  have hhead : q.1 = a := by
    simpa [coveringRay] using
      congrArg Prod.fst hqeq
  have ha_zero : a = 0 := by
    linarith [hq0, hhead]
  apply hq_ne
  rw [hqeq, ha_zero]
  simp

/-- A nonzero head-zero direction cannot lie on the negative-`u` ray. -/
private lemma negativeHeadRay_not_sameRay_of_head_zero
    {q : ℝ × (Fin n → ℝ)}
    (hq_ne : q ≠ 0)
    (hq0 : q.1 = 0) :
    ¬ SameRay ℝ q
      (negativeHeadRay : ℝ × (Fin n → ℝ)) := by
  -- Any same-ray multiple of the negative-`u` ray has negative first coordinate unless the scalar
  -- is zero, which would again force the whole vector to vanish.
  intro hsame
  have hneg_ne :
      (negativeHeadRay : ℝ × (Fin n → ℝ)) ≠ 0 := by
    simp [negativeHeadRay]
  rcases hsame.exists_nonneg_right hneg_ne with ⟨a, ha, hqeq⟩
  have hhead : q.1 = -a := by
    simpa [negativeHeadRay] using
      congrArg Prod.fst hqeq
  have ha_zero : a = 0 := by
    linarith [hq0, hhead]
  apply hq_ne
  rw [hqeq, ha_zero]
  simp

/-- The covering and negative-`u` candidates generate different rays. -/
private lemma coveringRay_not_sameRay_negativeHeadRay :
    ¬ SameRay ℝ
      (coveringRay : ℝ × (Fin n → ℝ))
      (negativeHeadRay : ℝ × (Fin n → ℝ)) := by
  -- Their first coordinates have opposite signs, so no nonnegative scaling can identify them.
  intro hsame
  have hneg_ne :
      (negativeHeadRay : ℝ × (Fin n → ℝ)) ≠ 0 := by
    simp [negativeHeadRay]
  rcases hsame.exists_nonneg_right hneg_ne with ⟨a, ha, hEq⟩
  have hhead : (1 : ℝ) = -a := by
    simpa [coveringRay,
      negativeHeadRay] using
      congrArg Prod.fst hEq
  linarith

/-- The all-ones covering direction generates an extreme ray when there is at least one coordinate. -/
lemma coveringRay_isExtremeRay
    (ci : Fin n → ℝ)
    (hn : 0 < n) :
    IsExtremeRayOfPolyhedron
      (dualPolyhedron ci)
      (coveringRay : ℝ × (Fin n → ℝ)) := by
  rw [isExtremeRayOfPolyhedron_iff]
  have hmem := coveringRay_mem_recessionCone ci
  have hne :
      (coveringRay : ℝ × (Fin n → ℝ)) ≠ 0 := by
    simp [coveringRay]
  refine
    (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      ⟨recessionPointedCone ℝ (dualPolyhedron ci), rfl⟩
      hmem hne).2 ?_
  rintro ⟨u, v, hu, hv, hu_ne, hv_ne, huv_not, μ₁, μ₂, hμ₁, hμ₂, hdecomp⟩
  change u ∈ recessionCone ℝ (dualPolyhedron ci) at hu
  change v ∈ recessionCone ℝ (dualPolyhedron ci) at hv
  rw [mem_recessionCone_dualPolyhedron_iff] at hu hv
  let j0 : Fin n := ⟨0, hn⟩
  have hhead : μ₁ * u.1 + μ₂ * v.1 = 1 := by
    simpa [coveringRay] using
      (congrArg Prod.fst hdecomp).symm
  have htail :
      ∀ j : Fin n, μ₁ * u.2 j + μ₂ * v.2 j = 1 := by
    intro j
    simpa [coveringRay,
      Pi.add_apply, Pi.smul_apply] using
      (congrArg (fun p ↦ p.2 j) hdecomp).symm
  have hu_eq : ∀ j : Fin n, u.2 j = u.1 := by
    intro j
    have hgap :
        μ₁ * (u.2 j - u.1) + μ₂ * (v.2 j - v.1) = 0 := by
      linarith [hhead, htail j]
    have hzero := positive_weighted_sum_eq_zero_of_nonneg
      hμ₁ hμ₂ (sub_nonneg.mpr (hu.2 j)) (sub_nonneg.mpr (hv.2 j)) hgap
    linarith [hzero.1]
  have hv_eq : ∀ j : Fin n, v.2 j = v.1 := by
    intro j
    have hgap :
        μ₁ * (u.2 j - u.1) + μ₂ * (v.2 j - v.1) = 0 := by
      linarith [hhead, htail j]
    have hzero := positive_weighted_sum_eq_zero_of_nonneg
      hμ₁ hμ₂ (sub_nonneg.mpr (hu.2 j)) (sub_nonneg.mpr (hv.2 j)) hgap
    linarith [hzero.2]
  have hu_head_nonneg : 0 ≤ u.1 := by
    simpa [hu_eq j0] using hu.1 j0
  have hv_head_nonneg : 0 ≤ v.1 := by
    simpa [hv_eq j0] using hv.1 j0
  have hu_head_ne : u.1 ≠ 0 := by
    intro hu0
    apply hu_ne
    refine Prod.ext hu0 ?_
    funext j
    simp [hu_eq j, hu0]
  have hv_head_ne : v.1 ≠ 0 := by
    intro hv0
    apply hv_ne
    refine Prod.ext hv0 ?_
    funext j
    simp [hv_eq j, hv0]
  have hu_head_pos : 0 < u.1 := lt_of_le_of_ne hu_head_nonneg hu_head_ne.symm
  have hv_head_pos : 0 < v.1 := lt_of_le_of_ne hv_head_nonneg hv_head_ne.symm
  have hu_same :
      SameRay ℝ u coveringRay := by
    have hu_repr :
        u = u.1 • coveringRay := by
      refine Prod.ext ?_ ?_
      · simp [coveringRay]
      · funext j
        simp [coveringRay, hu_eq j]
    rw [hu_repr]
    exact SameRay.sameRay_pos_smul_left
      coveringRay hu_head_pos
  have hv_same :
      SameRay ℝ v coveringRay := by
    have hv_repr :
        v = v.1 • coveringRay := by
      refine Prod.ext ?_ ?_
      · simp [coveringRay]
      · funext j
        simp [coveringRay, hv_eq j]
    rw [hv_repr]
    exact SameRay.sameRay_pos_smul_left
      coveringRay hv_head_pos
  have huv_same : SameRay ℝ u v :=
    SameRay.trans hu_same hv_same.symm (fun hzero ↦ False.elim (hne hzero))
  exact huv_not huv_same

/-- The negative-head direction generates an extreme ray when there is at least one coordinate. -/
lemma negativeHeadRay_isExtremeRay
    (ci : Fin n → ℝ)
    (hn : 0 < n) :
    IsExtremeRayOfPolyhedron
      (dualPolyhedron ci)
      (negativeHeadRay : ℝ × (Fin n → ℝ)) := by
  rw [isExtremeRayOfPolyhedron_iff]
  have hmem := negativeHeadRay_mem_recessionCone ci
  have hne :
      (negativeHeadRay : ℝ × (Fin n → ℝ)) ≠ 0 := by
    simp [negativeHeadRay]
  refine
    (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      ⟨recessionPointedCone ℝ (dualPolyhedron ci), rfl⟩
      hmem hne).2 ?_
  rintro ⟨u, v, hu, hv, hu_ne, hv_ne, huv_not, μ₁, μ₂, hμ₁, hμ₂, hdecomp⟩
  change u ∈ recessionCone ℝ (dualPolyhedron ci) at hu
  change v ∈ recessionCone ℝ (dualPolyhedron ci) at hv
  rw [mem_recessionCone_dualPolyhedron_iff] at hu hv
  let j0 : Fin n := ⟨0, hn⟩
  have hhead : μ₁ * u.1 + μ₂ * v.1 = -1 := by
    simpa [negativeHeadRay] using
      (congrArg Prod.fst hdecomp).symm
  have htail_zero :
      ∀ j : Fin n, μ₁ * u.2 j + μ₂ * v.2 j = 0 := by
    intro j
    simpa [negativeHeadRay,
      Pi.add_apply, Pi.smul_apply] using
      (congrArg (fun p ↦ p.2 j) hdecomp).symm
  have hu_zero : ∀ j : Fin n, u.2 j = 0 := by
    intro j
    have hzero := positive_weighted_sum_eq_zero_of_nonneg
      hμ₁ hμ₂ (hu.1 j) (hv.1 j) (htail_zero j)
    exact hzero.1
  have hv_zero : ∀ j : Fin n, v.2 j = 0 := by
    intro j
    have hzero := positive_weighted_sum_eq_zero_of_nonneg
      hμ₁ hμ₂ (hu.1 j) (hv.1 j) (htail_zero j)
    exact hzero.2
  have hu_head_nonpos : u.1 ≤ 0 := by
    simpa [hu_zero j0] using hu.2 j0
  have hv_head_nonpos : v.1 ≤ 0 := by
    simpa [hv_zero j0] using hv.2 j0
  have hu_head_ne : u.1 ≠ 0 := by
    intro hu0
    apply hu_ne
    refine Prod.ext hu0 ?_
    funext j
    simp [hu_zero j]
  have hv_head_ne : v.1 ≠ 0 := by
    intro hv0
    apply hv_ne
    refine Prod.ext hv0 ?_
    funext j
    simp [hv_zero j]
  have hu_head_neg : u.1 < 0 := lt_of_le_of_ne hu_head_nonpos hu_head_ne
  have hv_head_neg : v.1 < 0 := lt_of_le_of_ne hv_head_nonpos hv_head_ne
  have hu_same :
      SameRay ℝ u negativeHeadRay := by
    have hu_repr :
        u = (-u.1) • negativeHeadRay := by
      refine Prod.ext ?_ ?_
      · simp [negativeHeadRay]
      · funext j
        simp [negativeHeadRay, hu_zero j]
    rw [hu_repr]
    exact SameRay.sameRay_pos_smul_left
      negativeHeadRay (by linarith)
  have hv_same :
      SameRay ℝ v negativeHeadRay := by
    have hv_repr :
        v = (-v.1) • negativeHeadRay := by
      refine Prod.ext ?_ ?_
      · simp [negativeHeadRay]
      · funext j
        simp [negativeHeadRay, hv_zero j]
    rw [hv_repr]
    exact SameRay.sameRay_pos_smul_left
      negativeHeadRay (by linarith)
  have huv_same : SameRay ℝ u v :=
    SameRay.trans hu_same hv_same.symm (fun hzero ↦ False.elim (hne hzero))
  exact huv_not huv_same

/-- For `n > 1`, each coordinate candidate is an extreme ray of the dual
polyhedron. -/
lemma coordinateRay_isExtremeRay
    (ci : Fin n → ℝ)
    {k : Fin n}
    (hn : 1 < n) :
    IsExtremeRayOfPolyhedron
      (dualPolyhedron ci)
      (coordinateRay k) := by
  rw [isExtremeRayOfPolyhedron_iff]
  have hmem := coordinateRay_mem_recessionCone ci k
  have hne : coordinateRay k ≠ 0 := by
    intro hzero
    have hcoord : ((coordinateRay k).2 k) = 0 := by
      simpa using congrArg (fun p ↦ p.2 k) hzero
    simp [coordinateRay] at hcoord
  refine
    (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      ⟨recessionPointedCone ℝ (dualPolyhedron ci), rfl⟩
      hmem hne).2 ?_
  rintro ⟨u, v, hu, hv, hu_ne, hv_ne, huv_not, μ₁, μ₂, hμ₁, hμ₂, hdecomp⟩
  change u ∈ recessionCone ℝ (dualPolyhedron ci) at hu
  change v ∈ recessionCone ℝ (dualPolyhedron ci) at hv
  rw [mem_recessionCone_dualPolyhedron_iff] at hu hv
  have hnontrivial : Nontrivial (Fin n) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    simpa using hn
  obtain ⟨j0, hj0⟩ := @exists_ne (Fin n) hnontrivial k
  have htail_zero :
      ∀ j : Fin n, j ≠ k → μ₁ * u.2 j + μ₂ * v.2 j = 0 := by
    intro j hj
    have hcoord :
        μ₁ * u.2 j + μ₂ * v.2 j =
          (coordinateRay k).2 j := by
      simpa [coordinateRay,
        Pi.add_apply, Pi.smul_apply] using
        (congrArg (fun p ↦ p.2 j) hdecomp).symm
    simpa [coordinateRay, hj] using hcoord
  have hu_zero_off : ∀ j : Fin n, j ≠ k → u.2 j = 0 := by
    intro j hj
    have hzero := positive_weighted_sum_eq_zero_of_nonneg
      hμ₁ hμ₂ (hu.1 j) (hv.1 j) (htail_zero j hj)
    exact hzero.1
  have hv_zero_off : ∀ j : Fin n, j ≠ k → v.2 j = 0 := by
    intro j hj
    have hzero := positive_weighted_sum_eq_zero_of_nonneg
      hμ₁ hμ₂ (hu.1 j) (hv.1 j) (htail_zero j hj)
    exact hzero.2
  have hu_head_nonpos : u.1 ≤ 0 := by
    simpa [hu_zero_off j0 hj0] using hu.2 j0
  have hv_head_nonpos : v.1 ≤ 0 := by
    simpa [hv_zero_off j0 hj0] using hv.2 j0
  have hhead_zero :
      μ₁ * (-u.1) + μ₂ * (-v.1) = 0 := by
    have hhead :
        μ₁ * u.1 + μ₂ * v.1 = 0 := by
      simpa [coordinateRay] using
        (congrArg Prod.fst hdecomp).symm
    linarith
  have hhead_terms := positive_weighted_sum_eq_zero_of_nonneg
    hμ₁ hμ₂ (by linarith) (by linarith) hhead_zero
  have hu_head_zero : u.1 = 0 := by linarith [hhead_terms.1]
  have hv_head_zero : v.1 = 0 := by linarith [hhead_terms.2]
  have hu_tail_ne : u.2 k ≠ 0 := by
    intro huk
    apply hu_ne
    refine Prod.ext hu_head_zero ?_
    funext j
    by_cases hj : j = k
    · subst hj
      simp [huk]
    · simp [hu_zero_off j hj]
  have hv_tail_ne : v.2 k ≠ 0 := by
    intro hvk
    apply hv_ne
    refine Prod.ext hv_head_zero ?_
    funext j
    by_cases hj : j = k
    · subst hj
      simp [hvk]
    · simp [hv_zero_off j hj]
  have hu_tail_pos : 0 < u.2 k := lt_of_le_of_ne (hu.1 k) hu_tail_ne.symm
  have hv_tail_pos : 0 < v.2 k := lt_of_le_of_ne (hv.1 k) hv_tail_ne.symm
  have hu_same :
      SameRay ℝ u (coordinateRay k) := by
    have hu_repr :
        u = u.2 k • coordinateRay k := by
      refine Prod.ext ?_ ?_
      · simp [coordinateRay, hu_head_zero]
      · funext j
        by_cases hj : j = k
        · subst hj
          simp [coordinateRay]
        · simp [coordinateRay, hj, hu_zero_off j hj]
    rw [hu_repr]
    exact SameRay.sameRay_pos_smul_left
      (coordinateRay k) hu_tail_pos
  have hv_same :
      SameRay ℝ v (coordinateRay k) := by
    have hv_repr :
        v = v.2 k • coordinateRay k := by
      refine Prod.ext ?_ ?_
      · simp [coordinateRay, hv_head_zero]
      · funext j
        by_cases hj : j = k
        · subst hj
          simp [coordinateRay]
        · simp [coordinateRay, hj, hv_zero_off j hj]
    rw [hv_repr]
    exact SameRay.sameRay_pos_smul_left
      (coordinateRay k) hv_tail_pos
  have huv_same : SameRay ℝ u v :=
    SameRay.trans hu_same hv_same.symm (fun hzero ↦ False.elim (hne hzero))
  exact huv_not huv_same

/-- A positive-head extreme ray must lie on the covering ray. -/
private lemma sameRay_coveringRay_of_head_pos
    (ci : Fin n → ℝ)
    {r : ℝ × (Fin n → ℝ)}
    (hr : r ≠ 0)
    (hExt : IsExtremeRayOfPolyhedron (dualPolyhedron ci) r)
    (hpos : 0 < r.1) :
    SameRay ℝ r coveringRay := by
  have hr_mem := dualExtremeRay_mem_recessionCone hExt
  have hnotproper := dualExtremeRay_not_properConicCombination hr hExt
  rw [mem_recessionCone_dualPolyhedron_iff] at hr_mem
  let q : ℝ × (Fin n → ℝ) := (0, fun j ↦ r.2 j - r.1)
  have hq_mem :
      q ∈ recessionCone ℝ (dualPolyhedron ci) := by
    -- The positive-head remainder keeps head `0` and leaves only the nonnegative slacks.
    rw [mem_recessionCone_dualPolyhedron_iff]
    constructor
    · intro j
      dsimp [q]
      linarith [hr_mem.2 j]
    · intro j
      dsimp [q]
      linarith [hr_mem.2 j]
  have hr_split :
      r = r.1 • coveringRay + q := by
    refine Prod.ext ?_ ?_
    · simp [q, coveringRay]
    · funext j
      simp [q, coveringRay,
        Pi.add_apply, Pi.smul_apply]
  by_cases hq_zero : q = 0
  · -- Once the slack remainder vanishes, `r` is a positive multiple of the covering ray.
    have hr_repr : r = r.1 • coveringRay := by
      simpa [hq_zero] using hr_split
    rw [hr_repr]
    exact SameRay.sameRay_pos_smul_left
      coveringRay hpos
  · -- A nonzero remainder would give a forbidden proper conic decomposition.
    have hproper :
        ProperConicCombinationOfDistinctConeRays
          (recessionCone ℝ (dualPolyhedron ci)) r := by
      refine ⟨coveringRay, q, ?_, ?_, ?_, ?_, ?_,
        r.1, 1, hpos, zero_lt_one, ?_⟩
      · exact coveringRay_mem_recessionCone ci
      · exact hq_mem
      · simp [coveringRay]
      · exact hq_zero
      · intro hsame
        exact coveringRay_not_sameRay_of_head_zero hq_zero rfl hsame.symm
      · simpa using hr_split
    exact False.elim (hnotproper hproper)

/-- A negative-head extreme ray must lie on the negative-`u` ray. -/
private lemma sameRay_negativeHeadRay_of_head_neg
    (ci : Fin n → ℝ)
    {r : ℝ × (Fin n → ℝ)}
    (hr : r ≠ 0)
    (hExt : IsExtremeRayOfPolyhedron (dualPolyhedron ci) r)
    (hneg : r.1 < 0) :
    SameRay ℝ r negativeHeadRay := by
  have hr_mem := dualExtremeRay_mem_recessionCone hExt
  have hnotproper := dualExtremeRay_not_properConicCombination hr hExt
  rw [mem_recessionCone_dualPolyhedron_iff] at hr_mem
  let q : ℝ × (Fin n → ℝ) := (0, fun j ↦ r.2 j)
  have hq_mem :
      q ∈ recessionCone ℝ (dualPolyhedron ci) := by
    -- The head-zero remainder is exactly the nonnegative tail of `r`.
    rw [mem_recessionCone_dualPolyhedron_iff]
    constructor
    · intro j
      simpa [q] using hr_mem.1 j
    · intro j
      simpa [q] using hr_mem.1 j
  have hr_split :
      r = (-r.1) • negativeHeadRay + q := by
    refine Prod.ext ?_ ?_
    · simp [q, negativeHeadRay]
    · funext j
      simp [q, negativeHeadRay,
        Pi.add_apply, Pi.smul_apply]
  by_cases hq_zero : q = 0
  · -- If the head-zero remainder vanishes, only the negative-`u` component survives.
    have hr_repr : r = (-r.1) • negativeHeadRay := by
      simpa [hq_zero] using hr_split
    rw [hr_repr]
    exact SameRay.sameRay_pos_smul_left
      negativeHeadRay (by linarith)
  · -- Otherwise the decomposition violates extremality because the two rays have different heads.
    have hproper :
        ProperConicCombinationOfDistinctConeRays
          (recessionCone ℝ (dualPolyhedron ci)) r := by
      refine ⟨negativeHeadRay, q, ?_, ?_, ?_, ?_, ?_,
        -r.1, 1, by linarith, zero_lt_one, ?_⟩
      · exact negativeHeadRay_mem_recessionCone ci
      · exact hq_mem
      · simp [negativeHeadRay]
      · exact hq_zero
      · intro hsame
        exact negativeHeadRay_not_sameRay_of_head_zero hq_zero rfl hsame.symm
      · simpa using hr_split
    exact False.elim (hnotproper hproper)

/-- A head-zero extreme ray has support on a single tail coordinate. -/
private lemma uniqueSupport_of_head_zero
    (ci : Fin n → ℝ)
    {r : ℝ × (Fin n → ℝ)}
    (hr : r ≠ 0)
    (hExt : IsExtremeRayOfPolyhedron (dualPolyhedron ci) r)
    (h0 : r.1 = 0) :
    ∃ k : Fin n, 0 < r.2 k ∧ ∀ j, j ≠ k → r.2 j = 0 := by
  classical
  have hr_mem := dualExtremeRay_mem_recessionCone hExt
  have hnotproper := dualExtremeRay_not_properConicCombination hr hExt
  rw [mem_recessionCone_dualPolyhedron_iff] at hr_mem
  have htail_exists : ∃ k : Fin n, r.2 k ≠ 0 := by
    by_contra hnone
    apply hr
    refine Prod.ext h0 ?_
    funext j
    by_contra hj
    exact hnone ⟨j, hj⟩
  obtain ⟨k, hk_ne⟩ := htail_exists
  have hk_pos : 0 < r.2 k := lt_of_le_of_ne (hr_mem.1 k) hk_ne.symm
  refine ⟨k, hk_pos, ?_⟩
  intro t ht
  by_contra ht_ne
  have ht_pos : 0 < r.2 t := by
    refine lt_of_le_of_ne (hr_mem.1 t) ?_
    exact fun hzero ↦ ht_ne hzero.symm
  let q : ℝ × (Fin n → ℝ) := (0, fun j ↦ if j = k then 0 else r.2 j)
  have hq_mem :
      q ∈ recessionCone ℝ (dualPolyhedron ci) := by
    -- Deleting one positive support coordinate keeps the vector in the head-zero orthant slice.
    rw [mem_recessionCone_dualPolyhedron_iff]
    constructor
    · intro j
      by_cases hj : j = k
      · simp [q, hj]
      · simp [q, hj, hr_mem.1 j]
    · intro j
      by_cases hj : j = k
      · simp [q, hj]
      · simp [q, hj, hr_mem.1 j]
  have hq_ne : q ≠ 0 := by
    intro hq_zero
    have hqt : q.2 t = 0 := by
      simpa using congrArg (fun p ↦ p.2 t) hq_zero
    have : r.2 t = 0 := by
      simpa [q, ht] using hqt
    exact ht_ne this
  have hcoord_ne :
      coordinateRay k ≠ 0 := by
    intro hcoord_zero
    have hkk :
        ((coordinateRay k).2 k) = 0 := by
      simpa using congrArg (fun p ↦ p.2 k) hcoord_zero
    simp [coordinateRay] at hkk
  have hdistinct :
      ¬ SameRay ℝ
        (coordinateRay k) q := by
    intro hsame
    rcases hsame.exists_nonneg_left hcoord_ne with ⟨a, ha, hEq⟩
    have hqt :
        q.2 t = 0 := by
      simpa [coordinateRay, ht, q] using
        (congrArg (fun p ↦ p.2 t) hEq).symm
    have : r.2 t = 0 := by
      simpa [q, ht] using hqt
    exact ht_ne this
  have hr_split :
      r = r.2 k • coordinateRay k + q := by
    refine Prod.ext ?_ ?_
    · simp [q, h0, coordinateRay]
    funext j
    by_cases hj : j = k
    · subst hj
      simp [q, coordinateRay,
        Pi.add_apply, Pi.smul_apply]
    · simp [q, coordinateRay, hj,
        Pi.add_apply, Pi.smul_apply]
  have hproper :
      ProperConicCombinationOfDistinctConeRays
        (recessionCone ℝ (dualPolyhedron ci)) r := by
    refine ⟨coordinateRay k, q, ?_, ?_, ?_, ?_, ?_,
      r.2 k, 1, hk_pos, zero_lt_one, ?_⟩
    · exact coordinateRay_mem_recessionCone ci k
    · exact hq_mem
    · exact hcoord_ne
    · exact hq_ne
    · exact hdistinct
    · simpa using hr_split
  exact False.elim (hnotproper hproper)

/-- A head-zero extreme ray is, for `n > 0`, a coordinate ray, and the
dimension restriction must in fact strengthen to `1 < n`. -/
private lemma sameRay_coordinateRay_of_head_zero
    (ci : Fin n → ℝ)
    (hn : 0 < n)
    {r : ℝ × (Fin n → ℝ)}
    (hr : r ≠ 0)
    (hExt : IsExtremeRayOfPolyhedron (dualPolyhedron ci) r)
    (h0 : r.1 = 0) :
    ∃ k : Fin n, 1 < n ∧
      SameRay ℝ r (coordinateRay k) := by
  have hnotproper := dualExtremeRay_not_properConicCombination hr hExt
  obtain ⟨k, hk_pos, huniq⟩ :=
    uniqueSupport_of_head_zero ci hr hExt h0
  have hr_repr :
      r = r.2 k • coordinateRay k := by
    refine Prod.ext ?_ ?_
    · simp [h0, coordinateRay]
    funext j
    by_cases hj : j = k
    · subst hj
      simp [coordinateRay]
    · simp [coordinateRay, hj, huniq j hj]
  have hsame :
      SameRay ℝ r (coordinateRay k) := by
    rw [hr_repr]
    exact SameRay.sameRay_pos_smul_left
      (coordinateRay k) hk_pos
  have hn1 : 1 < n := by
    by_contra hnot
    have hEq : n = 1 := by
      apply le_antisymm (Nat.le_of_not_gt hnot)
      exact Nat.succ_le_of_lt hn
    subst hEq
    have hr_split :
        r = r.2 k • coveringRay +
          r.2 k • negativeHeadRay := by
      refine Prod.ext ?_ ?_
      · simp [h0, coveringRay,
          negativeHeadRay]
      · funext j
        have hjk : j = k := Subsingleton.elim _ _
        subst hjk
        simp [coveringRay,
          negativeHeadRay]
    have hproper :
        ProperConicCombinationOfDistinctConeRays
          (recessionCone ℝ (dualPolyhedron ci)) r := by
      refine ⟨coveringRay,
        negativeHeadRay, ?_, ?_, ?_, ?_, ?_,
        r.2 k, r.2 k, hk_pos, hk_pos, ?_⟩
      · exact coveringRay_mem_recessionCone ci
      · exact negativeHeadRay_mem_recessionCone ci
      · simp [coveringRay]
      · simp [negativeHeadRay]
      · exact coveringRay_not_sameRay_negativeHeadRay
      · simpa using hr_split
    exact False.elim (hnotproper hproper)
  exact ⟨k, hn1, hsame⟩

/-- In positive dimension `n`, a nonzero direction generates an extreme ray of the dual polyhedron
exactly when it lies on the covering ray, the negative-head ray, or, for `1 < n`, a coordinate ray. -/
theorem isExtremeRay_dualPolyhedron_iff
    (ci : Fin n → ℝ)
    (hn : 0 < n)
    {r : ℝ × (Fin n → ℝ)}
    (hr : r ≠ 0) :
    IsExtremeRayOfPolyhedron (dualPolyhedron ci) r ↔
      SameRay ℝ r coveringRay ∨
        SameRay ℝ r negativeHeadRay ∨
          ∃ k : Fin n,
            1 < n ∧ SameRay ℝ r
              (coordinateRay k) := by
  constructor
  · intro hExt
    have hr_mem := dualExtremeRay_mem_recessionCone hExt
    rw [mem_recessionCone_dualPolyhedron_iff] at hr_mem
    by_cases hpos : 0 < r.1
    · -- A positive head leaves only the covering-ray component in the canonical decomposition.
      exact Or.inl (sameRay_coveringRay_of_head_pos ci hr hExt hpos)
    · by_cases hneg : r.1 < 0
      · -- A negative head leaves only the negative-`u` component.
        exact Or.inr (Or.inl (sameRay_negativeHeadRay_of_head_neg ci hr hExt hneg))
      · -- With zero head, extremality forces support on a single tail coordinate.
        have h0 : r.1 = 0 := by
          linarith
        exact Or.inr (Or.inr
          (sameRay_coordinateRay_of_head_zero ci hn hr hExt h0))
  · intro hclass
    rw [isExtremeRayOfPolyhedron_iff]
    rcases hclass with hcover | hneg | ⟨k, hn1, hcoord⟩
    · -- Extreme-rayhood is preserved along the same covering ray.
      have hcover_ext :
          IsExtremeRayOfCone
            (recessionCone ℝ (dualPolyhedron ci))
            coveringRay := by
        simpa [isExtremeRayOfPolyhedron_iff] using coveringRay_isExtremeRay ci hn
      exact isExtremeRayOfCone_of_sameRay hcover_ext hcover.symm hr
    · -- The negative-`u` candidate gives the second extreme-ray family.
      have hneg_ext :
          IsExtremeRayOfCone
            (recessionCone ℝ (dualPolyhedron ci))
            negativeHeadRay := by
        simpa [isExtremeRayOfPolyhedron_iff] using negativeHeadRay_isExtremeRay ci hn
      exact isExtremeRayOfCone_of_sameRay hneg_ext hneg.symm hr
    · -- For `n > 1`, the head-zero singleton-support rays are exactly the coordinate rays.
      have hcoord_ext :
          IsExtremeRayOfCone
            (recessionCone ℝ (dualPolyhedron ci))
            (coordinateRay k) := by
        simpa [isExtremeRayOfPolyhedron_iff] using
          coordinateRay_isExtremeRay ci hn1
      exact isExtremeRayOfCone_of_sameRay hcoord_ext hcoord.symm hr

end CappedSimplexLP
