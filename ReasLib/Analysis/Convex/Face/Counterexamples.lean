/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Face.Direction
public import ReasLib.Analysis.Convex.RecessionCone.ParabolicEpigraph
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for extreme and exposed faces

The origin of the epigraph of `t ↦ (max t 0)²`, embedded in a plane, is extreme and
admits no exposing functional. The upward direction of the parabolic epigraph is extreme
and exposed in its recession cone, while the epigraph has no vertical half-line face.
The convex hull of a disk and a vertical segment is compact, but its extreme points
accumulate at a nonextreme point.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 18.
-/

@[expose] public section

/-- The epigraph of `r ↦ (max r 0)^2` in the coordinate plane `x 2 = 0` in `ℝ³`. -/
private abbrev exampleC : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ (max (x 0) 0) ^ 2 ≤ x 1}

/-- A convex-combination bound for `r ↦ (max r 0)^2`. -/
private lemma max_sq_le_convex_comb {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (max (a * x + b * y) 0) ^ 2 ≤ a * (max x 0) ^ 2 + b * (max y 0) ^ 2 := by
  set u : ℝ := max x 0
  set v : ℝ := max y 0
  have hx_le : a * x ≤ a * u := mul_le_mul_of_nonneg_left (le_max_left x 0) ha
  have hy_le : b * y ≤ b * v := mul_le_mul_of_nonneg_left (le_max_left y 0) hb
  have hxy_le : a * x + b * y ≤ a * u + b * v := add_le_add hx_le hy_le
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    exact le_max_right _ _
  have hv_nonneg : 0 ≤ v := by
    dsimp [v]
    exact le_max_right _ _
  have hsum_nonneg : 0 ≤ a * u + b * v := by
    exact add_nonneg (mul_nonneg ha hu_nonneg) (mul_nonneg hb hv_nonneg)
  have hmax_le : max (a * x + b * y) 0 ≤ a * u + b * v := by
    exact (max_le_iff).2 ⟨hxy_le, hsum_nonneg⟩
  have hmax_nonneg : 0 ≤ max (a * x + b * y) 0 := le_max_right _ _
  have hsq1 : (max (a * x + b * y) 0) ^ 2 ≤ (a * u + b * v) ^ 2 := by
    have h := mul_le_mul hmax_le hmax_le hmax_nonneg hsum_nonneg
    simpa [pow_two] using h
  have hconv : ConvexOn ℝ (Set.univ : Set ℝ) (fun t : ℝ => t ^ 2) := by
    simpa using (Even.convexOn_pow (n := 2) (by decide : Even (2 : ℕ)))
  have hsq2 : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    have h := hconv.2 (by simp : u ∈ (Set.univ : Set ℝ)) (by simp : v ∈ (Set.univ : Set ℝ))
      ha hb hab
    simpa [smul_eq_mul, pow_two] using h
  exact le_trans hsq1 hsq2

/-- The truncated-square epigraph in the coordinate plane is convex. -/
private lemma convex_exampleC : Convex ℝ exampleC := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx2, hxineq⟩
  rcases hy with ⟨hy2, hyineq⟩
  have h2 : (a • x + b • y) 2 = 0 := by
    simp [hx2, hy2]
  have hsq :
      (max ((a • x + b • y) 0) 0) ^ 2 ≤
        a * (max (x 0) 0) ^ 2 + b * (max (y 0) 0) ^ 2 := by
    simpa [smul_eq_mul] using
      (max_sq_le_convex_comb (x := x 0) (y := y 0) (a := a) (b := b) ha hb hab)
  have hineq :
      (max ((a • x + b • y) 0) 0) ^ 2 ≤ (a • x + b • y) 1 := by
    have hineq' :
        a * (max (x 0) 0) ^ 2 + b * (max (y 0) 0) ^ 2 ≤ a * (x 1) + b * (y 1) := by
      have hx' : a * (max (x 0) 0) ^ 2 ≤ a * x 1 := mul_le_mul_of_nonneg_left hxineq ha
      have hy' : b * (max (y 0) 0) ^ 2 ≤ b * y 1 := mul_le_mul_of_nonneg_left hyineq hb
      exact add_le_add hx' hy'
    have h := le_trans hsq hineq'
    simpa [smul_eq_mul] using h
  exact ⟨h2, hineq⟩

/-- The origin is an extreme point of the truncated-square epigraph in the coordinate plane. -/
private lemma isExtremePoint_origin_exampleC :
    IsExtremePoint (𝕜 := ℝ) exampleC (0 : EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨by simp [exampleC], ?_⟩
  intro y z hy hz hseg
  rcases hy with ⟨hy2, hyineq⟩
  rcases hz with ⟨hz2, hzineq⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hsum⟩
  have h1_eq : a * y 1 + b * z 1 = (0 : ℝ) := by
    have h1 := congrArg (fun v => v 1) hsum
    simpa [smul_eq_mul, add_comm, add_left_comm, add_assoc] using h1
  have hy1_nonneg : 0 ≤ y 1 := by
    have hnonneg : 0 ≤ (max (y 0) 0) ^ 2 := by exact sq_nonneg _
    exact le_trans hnonneg hyineq
  have hz1_nonneg : 0 ≤ z 1 := by
    have hnonneg : 0 ≤ (max (z 0) 0) ^ 2 := by exact sq_nonneg _
    exact le_trans hnonneg hzineq
  have hy1_eq : y 1 = 0 := by nlinarith [h1_eq, ha, hb, hy1_nonneg, hz1_nonneg]
  have hz1_eq : z 1 = 0 := by nlinarith [h1_eq, ha, hb, hy1_nonneg, hz1_nonneg]
  have hy0_le : y 0 ≤ 0 := by
    have hle : (max (y 0) 0) ^ 2 ≤ 0 := by
      simpa [hy1_eq] using hyineq
    have hnonneg : 0 ≤ (max (y 0) 0) ^ 2 := by exact sq_nonneg _
    have hsq : (max (y 0) 0) ^ 2 = 0 := by
      exact le_antisymm hle hnonneg
    have hmax0 : max (y 0) 0 = 0 := by
      have hnonneg : 0 ≤ max (y 0) 0 := le_max_right _ _
      nlinarith [hsq, hnonneg]
    have hy0_le' : y 0 ≤ max (y 0) 0 := le_max_left _ _
    simpa [hmax0] using hy0_le'
  have hz0_le : z 0 ≤ 0 := by
    have hle : (max (z 0) 0) ^ 2 ≤ 0 := by
      simpa [hz1_eq] using hzineq
    have hnonneg : 0 ≤ (max (z 0) 0) ^ 2 := by exact sq_nonneg _
    have hsq : (max (z 0) 0) ^ 2 = 0 := by
      exact le_antisymm hle hnonneg
    have hmax0 : max (z 0) 0 = 0 := by
      have hnonneg : 0 ≤ max (z 0) 0 := le_max_right _ _
      nlinarith [hsq, hnonneg]
    have hz0_le' : z 0 ≤ max (z 0) 0 := le_max_left _ _
    simpa [hmax0] using hz0_le'
  have h0_eq : a * y 0 + b * z 0 = (0 : ℝ) := by
    have h0 := congrArg (fun v => v 0) hsum
    simpa [smul_eq_mul, add_comm, add_left_comm, add_assoc] using h0
  have hy0_eq : y 0 = 0 := by nlinarith [h0_eq, ha, hb, hy0_le, hz0_le]
  have hz0_eq : z 0 = 0 := by nlinarith [h0_eq, ha, hb, hy0_le, hz0_le]
  have hy_eq : y = (0 : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i
    · simp [hy0_eq]
    · simp [hy1_eq]
    · simp [hy2]
  have hz_eq : z = (0 : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i
    · simp [hz0_eq]
    · simp [hz1_eq]
    · simp [hz2]
  exact ⟨hy_eq, hz_eq⟩

/-- The origin of the truncated-square epigraph in the coordinate plane is not exposed
by any linear functional. -/
private lemma not_isExposedPoint_origin_exampleC :
    ¬ IsExposedPoint exampleC (0 : EuclideanSpace ℝ (Fin 3)) := by
  intro hExposed
  dsimp [IsExposedPoint, IsExposedFace] at hExposed
  rcases hExposed with ⟨_hconv, _hFace_sub, ⟨h, hFace_eq⟩⟩
  have h0max : (0 : EuclideanSpace ℝ (Fin 3)) ∈ maximizers exampleC h := by
    have h0mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
      simp
    simpa [hFace_eq] using h0mem
  rcases (mem_maximizers_iff (C := exampleC) (h := h) (x := 0)).1 h0max with ⟨_h0C, hmax_le⟩
  have hle : ∀ y ∈ exampleC, h y ≤ 0 := by
    intro y hy
    have := hmax_le y hy
    simpa using this
  let v0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let v1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let a : ℝ := h v0
  let b : ℝ := h v1
  have hv0_neg_mem : (-1 : ℝ) • v0 ∈ exampleC := by
    have hneg : (-1 : ℝ) ≤ 0 := by linarith
    refine ⟨?_, ?_⟩
    · simp [v0]
    · have hmax : max (-1 : ℝ) 0 = 0 := by
        exact max_eq_right hneg
      simp [v0]
  have ha_nonneg : 0 ≤ a := by
    have hneg := hle ((-1 : ℝ) • v0) hv0_neg_mem
    have hneg' : h ((-1 : ℝ) • v0) = -a := by
      simp [a, v0]
    have : -a ≤ 0 := by
      simpa [hneg'] using hneg
    linarith
  have hv1_mem : v1 ∈ exampleC := by
    refine ⟨?_, ?_⟩
    · simp [v1]
    · simp [v1]
  have hb_nonpos : b ≤ 0 := by
    have hb := hle v1 hv1_mem
    simpa [b] using hb
  by_cases ha : a = 0
  · have hy_mem : (-1 : ℝ) • v0 ∈ maximizers exampleC h := by
      have hy_eq : h ((-1 : ℝ) • v0) = h (0 : EuclideanSpace ℝ (Fin 3)) := by
        have hneg' : h ((-1 : ℝ) • v0) = -a := by
          simp [a, v0]
        calc
          h ((-1 : ℝ) • v0) = -a := hneg'
          _ = 0 := by simp [ha]
          _ = h (0 : EuclideanSpace ℝ (Fin 3)) := by simp
      exact mem_maximizers_of_mem_of_eq_value
        (C := exampleC) (h := h) (x := 0) (x' := (-1 : ℝ) • v0) h0max hv0_neg_mem hy_eq
    have hy_ne : (-1 : ℝ) • v0 ≠ (0 : EuclideanSpace ℝ (Fin 3)) := by
      intro hzero
      have hcoord := congrArg (fun v => v 0) hzero
      simp [v0] at hcoord
    have hy_in_singleton : (-1 : ℝ) • v0 ∈ ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
      simpa [hFace_eq] using hy_mem
    exact hy_ne (by simpa using hy_in_singleton)
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (ne_comm.mp ha)
    have hb_neg : b < 0 := by
      by_contra hb0
      have hb0' : b = 0 := le_antisymm hb_nonpos (le_of_not_gt hb0)
      have hv0v1_mem : v0 + v1 ∈ exampleC := by
        refine ⟨?_, ?_⟩
        · simp [v0, v1]
        · simp [v0, v1]
      have hpos := hle (v0 + v1) hv0v1_mem
      have hcalc : h (v0 + v1) = a := by
        simp [a, b, v0, v1, hb0']
      have : a ≤ 0 := by
        simpa [hcalc] using hpos
      exact (lt_irrefl _ (lt_of_lt_of_le ha_pos this))
    let x0 : ℝ := -a / b
    have hx0_pos : 0 < x0 := by
      have hbpos : 0 < -b := by linarith
      have hx0' : 0 < a / (-b) := div_pos ha_pos hbpos
      have hx0_eq : x0 = a / (-b) := by
        simp [x0, div_neg, neg_div]
      simpa [hx0_eq] using hx0'
    let y : EuclideanSpace ℝ (Fin 3) := x0 • v0 + (x0 ^ 2) • v1
    have hy_mem : y ∈ exampleC := by
      have hx0_nonneg : 0 ≤ x0 := le_of_lt hx0_pos
      refine ⟨?_, ?_⟩
      · simp [y, v0, v1]
      · have hmax : max x0 0 = x0 := by
          exact max_eq_left hx0_nonneg
        simp [y, v0, v1, hmax]
    have hy_eq : h y = h (0 : EuclideanSpace ℝ (Fin 3)) := by
      have hcalc :
          h y = x0 * a + (x0 ^ 2) * b := by
        calc
          h y = h (x0 • v0) + h ((x0 ^ 2) • v1) := by
            simp [y]
          _ = x0 • h v0 + (x0 ^ 2) • h v1 := by
            simp
          _ = x0 * a + (x0 ^ 2) * b := by
            simp [a, b, smul_eq_mul]
      have hzero : x0 * a + (x0 ^ 2) * b = 0 := by
        have hb_ne : b ≠ 0 := ne_of_lt hb_neg
        have hlin : a + b * x0 = 0 := by
          dsimp [x0]
          have hmul : b * (-a / b) = -a := by
            field_simp [hb_ne]
          calc
            a + b * (-a / b) = a + (-a) := by
              simp [hmul]
            _ = 0 := by ring
        calc
          x0 * a + (x0 ^ 2) * b
              = x0 * (a + b * x0) := by
                  ring
          _ = x0 * 0 := by
                  simp [hlin]
          _ = 0 := by simp
      simp [hcalc, hzero]
    have hy_max : y ∈ maximizers exampleC h :=
      mem_maximizers_of_mem_of_eq_value
        (C := exampleC) (h := h) (x := 0) (x' := y) h0max hy_mem hy_eq
    have hy_ne : y ≠ (0 : EuclideanSpace ℝ (Fin 3)) := by
      intro hzero
      have hcoord := congrArg (fun v => v 0) hzero
      have : x0 = 0 := by
        simpa [y, v0, v1] using hcoord
      have hx0_eq : (0 : ℝ) = x0 := by
        simpa using this.symm
      linarith [hx0_pos, hx0_eq]
    have hy_in_singleton : y ∈ ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
      simpa [hFace_eq] using hy_max
    exact hy_ne (by simpa using hy_in_singleton)

/-- A convex set in `ℝ³` can have an extreme point that is not exposed. The origin in
the epigraph of the truncated square in a coordinate plane is such a point. -/
theorem exists_isExtremePoint_not_isExposedPoint :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)),
      Convex ℝ C ∧ IsExtremePoint (𝕜 := ℝ) C x ∧ ¬ IsExposedPoint C x := by
  refine ⟨exampleC, 0, convex_exampleC, isExtremePoint_origin_exampleC, ?_⟩
  simpa using not_isExposedPoint_origin_exampleC

/-- The parabola epigraph in `ℝ²`. -/
abbrev parabolaSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ≥ (x 0) ^ 2}

/-- The vertical direction in `ℝ²`. -/
abbrev verticalDir : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- The parabola epigraph is convex. -/
lemma convex_parabola_set : Convex ℝ parabolaSet := by
  intro x hx y hy a b ha hb hab
  have hx' : x 1 ≥ (x 0) ^ 2 := by simpa [parabolaSet] using hx
  have hy' : y 1 ≥ (y 0) ^ 2 := by simpa [parabolaSet] using hy
  have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
    have hconv : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x ^ 2) := by
      simpa using (Even.convexOn_pow (n := 2) (by decide : Even (2 : ℕ)))
    have hx0 : x 0 ∈ (Set.univ : Set ℝ) := by simp
    have hy0 : y 0 ∈ (Set.univ : Set ℝ) := by simp
    have h := hconv.2 hx0 hy0 ha hb hab
    simpa [smul_eq_mul, pow_two] using h
  have hineq : a * x 1 + b * y 1 ≥ (a * x 0 + b * y 0) ^ 2 := by
    have h1 : a * (x 0) ^ 2 + b * (y 0) ^ 2 ≤ a * x 1 + b * y 1 := by
      nlinarith [hx', hy', ha, hb]
    exact le_trans hsq h1
  have hineq' : (a • x + b • y) 1 ≥ ((a • x + b • y) 0) ^ 2 := by
    simpa using hineq
  simpa [parabolaSet] using hineq'

/-- The parabola epigraph has no vertical half-line faces. -/
lemma parabola_no_vertical_halfLineFace {x0 : EuclideanSpace ℝ (Fin 2)}
    {C' : Set (EuclideanSpace ℝ (Fin 2))}
    (hC' : C' = (fun t : ℝ => x0 + t • verticalDir) '' Set.Ici (0 : ℝ)) :
    ¬ IsFace (𝕜 := ℝ) parabolaSet C' := by
  intro hface
  set s : ℝ := 2 * |x0 0| + 1
  have hs_nonneg : 0 ≤ s := by nlinarith [abs_nonneg (x0 0)]
  let m : EuclideanSpace ℝ (Fin 2) := x0 + s • verticalDir
  let p : EuclideanSpace ℝ (Fin 2) := !₂[x0 0 - 1, x0 1 + s]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[x0 0 + 1, x0 1 + s]
  have hx0C' : x0 ∈ C' := by
    have hx0C' :
        x0 + (0 : ℝ) • verticalDir ∈ (fun t : ℝ => x0 + t • verticalDir) '' Set.Ici (0 : ℝ) :=
      ⟨0, by simp, by simp⟩
    rw [hC']
    convert hx0C' using 1
    · simp
  have hx0C : x0 ∈ parabolaSet := hface.2.subset hx0C'
  have hx0C1 : x0 1 ≥ (x0 0) ^ 2 := by simpa [parabolaSet] using hx0C
  have hpC : p ∈ parabolaSet := by
    have hle : -x0 0 ≤ |x0 0| := neg_le_abs (x0 0)
    have hineq : x0 1 + s ≥ (x0 0 - 1) ^ 2 := by
      nlinarith [hx0C1, hle]
    have hp' : p 1 ≥ (p 0) ^ 2 := by simpa [p] using hineq
    simpa [parabolaSet] using hp'
  have hqC : q ∈ parabolaSet := by
    have hle : x0 0 ≤ |x0 0| := le_abs_self (x0 0)
    have hineq : x0 1 + s ≥ (x0 0 + 1) ^ 2 := by
      nlinarith [hx0C1, hle]
    have hq' : q 1 ≥ (q 0) ^ 2 := by simpa [q] using hineq
    simpa [parabolaSet] using hq'
  have hmC' : m ∈ C' := by
    have : m ∈ (fun t : ℝ => x0 + t • verticalDir) '' Set.Ici (0 : ℝ) := ⟨s, hs_nonneg, rfl⟩
    simpa [m, hC'] using this
  have hmseg : m ∈ openSegment ℝ p q := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i
    · simp [m, p, q, verticalDir]
      ring
    · simp [m, p, q, verticalDir]
      ring
  have hpC' : p ∈ C' :=
    hface.2.left_mem_of_mem_openSegment (x := p) (y := q) (z := m) hpC hqC hmC' hmseg
  rcases (by simpa [hC'] using hpC') with ⟨t, ht, ht_eq⟩
  have hcoord : (x0 0 : ℝ) = x0 0 - 1 := by
    have hcoord' := congrArg (fun v => v 0) ht_eq
    simpa [p, verticalDir] using hcoord'
  linarith

/-- A closed convex set in `ℝ²` can have a recession cone with an extreme direction
that is not extreme in the original set. The vertical direction of the parabolic
epigraph gives such an example. -/
theorem exists_isExtremeDirection_recessionCone_not_isExtremeDirection :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (d : EuclideanSpace ℝ (Fin 2)),
      IsClosed C ∧ Convex ℝ C ∧
        IsExtremeDirection (𝕜 := ℝ) (Set.rayRecessionCone ℝ C) d ∧ ¬ IsExtremeDirection (𝕜 := ℝ) C d := by
  classical
  let C : Set (EuclideanSpace ℝ (Fin 2)) := parabolaSet
  let d : EuclideanSpace ℝ (Fin 2) := verticalDir
  have hCclosed : IsClosed C := by
    simpa [C, parabolaSet] using isClosed_parabola
  have hCconv : Convex ℝ C := by
    simpa [C, parabolaSet] using convex_parabola_set
  have hdne : d ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro hd0
    have h := congrArg (fun v => v 1) hd0
    have h' : (1 : ℝ) = 0 := by
      simp [d] at h
    exact one_ne_zero h'
  have hrec_eq' :
      Set.rayRecessionCone ℝ C = {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∧ 0 ≤ z 1} := by
    simpa only [C, parabolaSet] using
      recessionCone_parabola_eq
  have hRay :
      {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∧ 0 ≤ z 1} =
        (fun t : ℝ => t • d) '' Set.Ici (0 : ℝ) := by
    ext z
    constructor
    · rintro ⟨hz0, hz1⟩
      refine ⟨z 1, hz1, ?_⟩
      ext i
      fin_cases i
      · simp [d, hz0]
      · simp [d]
    · rintro ⟨t, ht, rfl⟩
      have ht' : 0 ≤ t := by simpa using ht
      simp [d, verticalDir, ht']
  have hrec_eq : Set.rayRecessionCone ℝ C = (fun t : ℝ => t • d) '' Set.Ici (0 : ℝ) :=
    hrec_eq'.trans hRay
  have hdir : IsDirectionOf (𝕜 := ℝ) (Set.rayRecessionCone ℝ C) d := by
    refine ⟨0, hdne, ?_⟩
    simpa using (hrec_eq : Set.rayRecessionCone ℝ C = (fun t : ℝ => t • d) '' Set.Ici (0 : ℝ))
  have hface : IsFace (𝕜 := ℝ) (Set.rayRecessionCone ℝ C) (Set.rayRecessionCone ℝ C) := by
    exact isFace_self (C := Set.rayRecessionCone ℝ C) (recessionCone_convex (C := C) hCconv)
  have hhalf : IsHalfLineFace (𝕜 := ℝ) (Set.rayRecessionCone ℝ C) (Set.rayRecessionCone ℝ C) := by
    exact ⟨hface, ⟨d, hdir⟩⟩
  have hExtreme : IsExtremeDirection (𝕜 := ℝ) (Set.rayRecessionCone ℝ C) d := by
    exact ⟨Set.rayRecessionCone ℝ C, hhalf, hdir⟩
  have hnotExtreme : ¬ IsExtremeDirection (𝕜 := ℝ) C d := by
    intro hdext
    rcases hdext with ⟨C', hhalf', hdir'⟩
    rcases hdir' with ⟨x0, _hdne, hC'Eq⟩
    exact parabola_no_vertical_halfLineFace (x0 := x0) (C' := C') hC'Eq hhalf'.1
  exact ⟨C, d, hCclosed, hCconv, hExtreme, hnotExtreme⟩

/-- The vertical direction of the closed convex parabolic epigraph in `ℝ²` is exposed
in its recession cone but is not exposed in the epigraph. -/
theorem exists_exposedDirection_rayRecessionCone_not_exposedDirection :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (d : EuclideanSpace ℝ (Fin 2)),
      IsClosed C ∧ Convex ℝ C ∧
        IsExposedDirection (Set.rayRecessionCone ℝ C) d ∧ ¬ IsExposedDirection C d := by
  let K := Set.rayRecessionCone ℝ parabolaSet
  have hdne : verticalDir ≠ 0 := by
    intro hd0
    have h : (1 : ℝ) = 0 := by
      simpa [verticalDir] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hd0
    exact one_ne_zero h
  have hrec : K = (fun t : ℝ => t • verticalDir) '' Set.Ici (0 : ℝ) := by
    change Set.rayRecessionCone ℝ parabolaSet = _
    rw [show Set.rayRecessionCone ℝ parabolaSet = _ from recessionCone_parabola_eq]
    ext z
    constructor
    · rintro ⟨hz0, hz1⟩
      refine ⟨z 1, hz1, ?_⟩
      ext i
      fin_cases i
      · simp [verticalDir, hz0]
      · simp [verticalDir]
    · rintro ⟨t, ht, rfl⟩
      have ht' : 0 ≤ t := ht
      simp [verticalDir, ht']
  have hdir : IsDirectionOf (𝕜 := ℝ) K verticalDir :=
    ⟨0, hdne, by simpa only [zero_add] using hrec⟩
  have hconvK : Convex ℝ K := recessionCone_convex convex_parabola_set
  have hExp : IsExposedDirection K verticalDir :=
    ⟨K, ⟨⟨isFace_self K hconvK, verticalDir, hdir⟩,
      hconvK, subset_rfl, 0, (maximizers_zero_eq K).symm⟩, hdir⟩
  refine ⟨parabolaSet, verticalDir, isClosed_parabola, convex_parabola_set, hExp, ?_⟩
  intro hd
  obtain ⟨C', hhalf, x0, _, hC'⟩ := isExtremeDirection_of_isExposedDirection hd
  exact parabola_no_vertical_halfLineFace (x0 := x0) (C' := C') hC' hhalf.1

namespace DiskSegmentHull

open Filter PiLp
open scoped Topology RealInnerProductSpace

noncomputable section

set_option maxHeartbeats 600000

/-- The closed unit disk in the `xy`-plane. -/
private def disk : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 2 = 0 ∧ (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}

/-- The vertical segment through `(1,0,0)` of length `2`. -/
private def verticalSegment : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 = 1 ∧ v 1 = 0 ∧ |v 2| ≤ 1}

/-- The union of the disk and the vertical segment. -/
private def generators : Set (EuclideanSpace ℝ (Fin 3)) :=
  disk ∪ verticalSegment

/-- The closed convex hull of the disk and the vertical segment. -/
private def hull : Set (EuclideanSpace ℝ (Fin 3)) :=
  closedConvexHull ℝ generators

/-- The midpoint of the vertical segment. -/
private def center : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.toLp (p := 2) (V := Fin 3 → ℝ) ![(1 : ℝ), 0, 0])

/-- The top endpoint of the vertical segment. -/
private def top : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.toLp (p := 2) (V := Fin 3 → ℝ) ![(1 : ℝ), 0, 1])

/-- The bottom endpoint of the vertical segment. -/
private def bottom : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.toLp (p := 2) (V := Fin 3 → ℝ) ![(1 : ℝ), 0, (-1 : ℝ)])

/-- The scalar sequence `yₙ = 1/(n+2)`. -/
private def height (n : ℕ) : ℝ :=
  (1 : ℝ) / ((n : ℝ) + 2)

/-- The sequence of points on the circle in the `xy`-plane. -/
private def circlePoint (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.toLp (p := 2) (V := Fin 3 → ℝ)
    ![Real.sqrt (1 - (height n) ^ 2), height n, (0 : ℝ)])

/-- The sequence `yₙ` is positive. -/
private lemma height_pos (n : ℕ) : 0 < height n := by
  have hpos : 0 < (n : ℝ) + 2 := by nlinarith
  simpa [height] using (one_div_pos.mpr hpos)

/-- The sequence satisfies `yₙ^2 < 1`. -/
private lemma height_sq_lt_one (n : ℕ) : (height n) ^ 2 < 1 := by
  have hge : (2 : ℝ) ≤ (n : ℝ) + 2 := by nlinarith
  have hle : height n ≤ (1 / 2 : ℝ) := by
    -- `n+2 ≥ 2` implies `1/(n+2) ≤ 1/2`
    have hle' : (1 : ℝ) / ((n : ℝ) + 2) ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hge
    simpa [height] using hle'
  have hsq : (height n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [hle, height_pos n]
  have hsq_lt : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  exact lt_of_le_of_lt hsq hsq_lt

/-- The point `qₙ` lies on the boundary circle of `disk`. -/
private lemma circlePoint_mem_disk (n : ℕ) : circlePoint n ∈ disk := by
  have h0 : 0 ≤ 1 - (height n) ^ 2 := by
    nlinarith [le_of_lt (height_sq_lt_one n)]
  have hsqrt :
      (Real.sqrt (1 - (height n) ^ 2)) ^ 2 = 1 - (height n) ^ 2 := by
    simpa [pow_two] using Real.sq_sqrt h0
  refine ⟨?_, ?_⟩
  · simp [circlePoint, toLp_apply]
  ·
    have hsum :
        (Real.sqrt (1 - (height n) ^ 2)) ^ 2 + (height n) ^ 2 ≤ 1 := by
      nlinarith [hsqrt]
    simpa [circlePoint, toLp_apply] using hsum

/-- Expand the squared norm in `ℝ³` as the sum of squares of coordinates. -/
private lemma norm_sq_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  -- `EuclideanSpace.norm_sq_eq` gives a sum over `Fin 3`, then we expand it.
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- The disk `disk` is contained in the closed unit ball. -/
private lemma disk_subset_unitBall :
    disk ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro v hv
  rcases hv with ⟨hv2, hxy⟩
  have hnormsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 :=
    norm_sq_eq v
  have hnormsq' : ‖v‖ ^ 2 ≤ 1 := by
    nlinarith [hnormsq, hv2, hxy]
  have hnorm : ‖v‖ ≤ 1 := by
    have hnonneg : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

/-- The disk `disk` is contained in a closed ball of radius `2`. -/
private lemma disk_subset_closedBall_two :
    disk ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
  intro v hv
  rcases hv with ⟨hv2, hxy⟩
  have hnormsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 :=
    norm_sq_eq v
  have hnormsq' : ‖v‖ ^ 2 ≤ 4 := by
    -- use `v 2 = 0` and the disk inequality
    nlinarith [hnormsq, hv2, hxy]
  have hnorm : ‖v‖ ≤ 2 := by
    have hnonneg : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

/-- The segment `verticalSegment` is contained in a closed ball of radius `2`. -/
private lemma segment_subset_closedBall_two :
    verticalSegment ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
  intro v hv
  rcases hv with ⟨hv0, hv1, hv2⟩
  have hnormsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 :=
    norm_sq_eq v
  have hnormsq' : ‖v‖ ^ 2 ≤ 4 := by
    -- bound each coordinate using `v 0 = 1`, `v 1 = 0`, and `|v 2| ≤ 1`
    have h2 : (v 2) ^ 2 ≤ 1 := by
      have h2' : |v 2| ^ 2 ≤ 1 := by
        have hnonneg : 0 ≤ |v 2| := abs_nonneg _
        nlinarith [hv2, hnonneg]
      simpa [pow_two, abs_mul_self] using h2'
    nlinarith [hnormsq, hv0, hv1, h2]
  have hnorm : ‖v‖ ≤ 2 := by
    have hnonneg : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

/-- The closed convex hull of the disk and segment is closed, bounded, and convex. -/
private lemma hull_closed_bounded_convex :
    IsClosed hull ∧ Bornology.IsBounded hull ∧ Convex ℝ hull := by
  refine ⟨isClosed_closedConvexHull, ?_, convex_closedConvexHull⟩
  have hC1 : Bornology.IsBounded disk := by
    exact (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset
      disk_subset_closedBall_two
  have hC2 : Bornology.IsBounded verticalSegment := by
    exact (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset
      segment_subset_closedBall_two
  have hS : Bornology.IsBounded generators := hC1.union hC2
  have hHull : Bornology.IsBounded (convexHull ℝ generators) := by
    simpa using (isBounded_convexHull (s := generators)).2 hS
  have hCeq : hull = closure (convexHull ℝ generators) := by
    simpa [hull] using
      (closedConvexHull_eq_closure_convexHull (𝕜 := ℝ) (s := generators))
  simpa [hCeq] using hHull.closure

/-- The midpoint of the vertical segment is not an extreme point of `hull`. -/
private lemma center_not_mem_extremePoints :
    center ∉ (hull).extremePoints ℝ := by
  classical
  have hpC2 : center ∈ verticalSegment := by
    simp [verticalSegment, center]
  have hpS : center ∈ generators := Or.inr hpC2
  have hpC : center ∈ hull :=
    (subset_closedConvexHull (𝕜 := ℝ) (s := generators)) hpS
  have hzTopC2 : top ∈ verticalSegment := by
    simp [verticalSegment, top]
  have hzBotC2 : bottom ∈ verticalSegment := by
    simp [verticalSegment, bottom]
  have hzTopC : top ∈ hull :=
    (subset_closedConvexHull (𝕜 := ℝ) (s := generators)) (Or.inr hzTopC2)
  have hzBotC : bottom ∈ hull :=
    (subset_closedConvexHull (𝕜 := ℝ) (s := generators)) (Or.inr hzBotC2)
  have hseg : center ∈ openSegment ℝ top bottom := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;>
      norm_num [center, top, bottom, toLp_apply]
  intro hpExt
  rcases (mem_extremePoints_iff_left (𝕜 := ℝ) (A := hull) (x := center)).1 hpExt
    with ⟨_hpC, hpExt'⟩
  have hEq := hpExt' _ hzTopC _ hzBotC hseg
  have hne : top ≠ center := by
    intro h
    have : (top : EuclideanSpace ℝ (Fin 3)) 2 =
        (center : EuclideanSpace ℝ (Fin 3)) 2 := congrArg (fun v => v 2) h
    simp [top, center, toLp_apply] at this
  exact hne hEq

/-- The sequence `yₙ` tends to `0`. -/
private lemma height_tendsto_zero : Tendsto height atTop (𝓝 (0 : ℝ)) := by
  have hf : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hf' :
      Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) 1).2 hf
  have hf'' : Tendsto (fun n : ℕ => ((n : ℝ) + 1 + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [Nat.cast_add, add_assoc, one_div] using hf'
  have hfun : (fun n : ℕ => ((n : ℝ) + 1 + 1)⁻¹) = height := by
    funext n
    have h1 : (1 : ℝ) + 1 = 2 := by norm_num
    simp [height, one_div, h1, add_assoc]
  simpa [hfun] using hf''

/-- The sequence of points on the circle converges to the midpoint of the vertical segment. -/
private lemma circlePoint_tendsto_center : Tendsto circlePoint atTop (𝓝 center) := by
  have hy : Tendsto height atTop (𝓝 (0 : ℝ)) := height_tendsto_zero
  have hy2 : Tendsto (fun n : ℕ => (height n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa [pow_two] using (hy.mul hy)
  have h1' :
      Tendsto (fun n : ℕ => 1 - (height n) ^ 2) atTop (𝓝 (1 - (0 : ℝ) ^ 2)) := by
    simpa using (tendsto_const_nhds.sub hy2)
  have h1 :
      Tendsto (fun n : ℕ => 1 - (height n) ^ 2) atTop (𝓝 (1 : ℝ)) := by
    simpa using h1'
  have hsqrt :
      Tendsto (fun n : ℕ => Real.sqrt (1 - (height n) ^ 2)) atTop (𝓝 (1 : ℝ)) := by
    have hsqrt' :
        Tendsto (fun n : ℕ => Real.sqrt (1 - (height n) ^ 2)) atTop
          (𝓝 (Real.sqrt (1 - (0 : ℝ) ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp h1'
    simpa using hsqrt'
  -- work in the underlying function space, then apply continuity of `toLp`
  let qfun : ℕ → (Fin 3 → ℝ) :=
    fun n => ![Real.sqrt (1 - (height n) ^ 2), height n, (0 : ℝ)]
  let pfun : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]
  have hfun : Tendsto qfun atTop (𝓝 pfun) := by
    refine tendsto_pi_nhds.2 ?_
    intro i
    fin_cases i
    · simpa [qfun, pfun] using hsqrt
    · simpa [qfun, pfun] using hy
    ·
      simp [qfun, pfun]
  have hcont :
      Continuous (WithLp.toLp (p := 2) (V := Fin 3 → ℝ)) :=
    (continuous_toLp (p := 2) (β := fun _ : Fin 3 => ℝ))
  change Tendsto (WithLp.toLp 2 ∘ qfun) atTop (𝓝 (WithLp.toLp 2 pfun))
  exact (hcont.tendsto pfun).comp hfun

/-- The `x`-coordinate of `qₙ` is strictly less than `1`. -/
private lemma circlePoint_firstCoord_lt_one (n : ℕ) :
    Real.sqrt (1 - (height n) ^ 2) < (1 : ℝ) := by
  have h0 : 0 ≤ 1 - (height n) ^ 2 := by
    nlinarith [le_of_lt (height_sq_lt_one n)]
  have hlt : 1 - (height n) ^ 2 < 1 := by
    nlinarith [height_pos n]
  have h := Real.sqrt_lt_sqrt h0 hlt
  simpa using h

/-- The point `qₙ` has norm `1`. -/
private lemma norm_circlePoint (n : ℕ) : ‖circlePoint n‖ = 1 := by
  have h0 : 0 ≤ 1 - (height n) ^ 2 := by
    nlinarith [le_of_lt (height_sq_lt_one n)]
  have hsqrt :
      (Real.sqrt (1 - (height n) ^ 2)) ^ 2 = 1 - (height n) ^ 2 := by
    simpa [pow_two] using Real.sq_sqrt h0
  have hnormsq :
      ‖circlePoint n‖ ^ 2 = 1 := by
    have hnormsq' :
        ‖circlePoint n‖ ^ 2 =
          (Real.sqrt (1 - (height n) ^ 2)) ^ 2 +
            (height n) ^ 2 + (0 : ℝ) ^ 2 := by
      simpa [circlePoint] using norm_sq_eq (circlePoint n)
    nlinarith [hnormsq', hsqrt]
  have hnonneg : 0 ≤ ‖circlePoint n‖ := norm_nonneg _
  nlinarith

/-- Any point in the convex hull of `generators` splits into a two-piece convex combination. -/
private lemma mem_convexHull_generators_decomp
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ convexHull ℝ generators) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ u ∈ convexHull ℝ disk, ∃ w ∈ convexHull ℝ verticalSegment,
        v = (1 - t) • u + t • w := by
  have hC1ne : (disk).Nonempty := by
    refine ⟨0, ?_⟩
    simp [disk]
  have hC2ne : (verticalSegment).Nonempty := by
    refine ⟨center, ?_⟩
    simp [verticalSegment, center]
  have hEq :
      convexHull ℝ generators =
        convexJoin ℝ (convexHull ℝ disk) (convexHull ℝ verticalSegment) := by
    simpa [generators] using
      (convexHull_union (𝕜 := ℝ) (s := disk) (t := verticalSegment) hC1ne hC2ne)
  have hv' :
      v ∈ convexJoin ℝ (convexHull ℝ disk) (convexHull ℝ verticalSegment) := by
    simpa [hEq] using hv
  rcases (mem_convexJoin).1 hv' with ⟨u, hu, w, hw, hvseg⟩
  rcases hvseg with ⟨a, b, ha, hb, hab, rfl⟩
  have hb' : b ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨hb, ?_⟩
    have : b ≤ a + b := by nlinarith [ha]
    simpa [hab] using this
  have ha' : a = 1 - b := by nlinarith [hab]
  refine ⟨b, hb', u, hu, w, hw, ?_⟩
  simp [ha']

/-- On the convex hull of `verticalSegment`, the supporting functional is at most `qₙ`'s `x`-coordinate. -/
private lemma inner_le_firstCoord_on_convexHull_segment (n : ℕ) :
    ∀ v ∈ convexHull ℝ verticalSegment,
      ⟪circlePoint n, v⟫ ≤ Real.sqrt (1 - (height n) ^ 2) := by
  classical
  let q := circlePoint n
  let q0 : ℝ := Real.sqrt (1 - (height n) ^ 2)
  have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | ⟪q, v⟫ ≤ q0} := by
    have hIic : Convex ℝ (Set.Iic q0) := convex_Iic q0
    simpa [Set.preimage, Set.mem_Iic, q0] using
      (hIic.linear_preimage (innerSL ℝ q).toLinearMap)
  have hsubset : verticalSegment ⊆ {v : EuclideanSpace ℝ (Fin 3) | ⟪q, v⟫ ≤ q0} := by
    intro v hv
    rcases hv with ⟨hv0, hv1, _hv2⟩
    have hinner : ⟪q, v⟫ = q0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, q, q0, hv0,
        hv1, circlePoint, star_trivial]
    simp [hinner.symm]
  have hHull : convexHull ℝ verticalSegment ⊆ {v : EuclideanSpace ℝ (Fin 3) | ⟪q, v⟫ ≤ q0} :=
    convexHull_min hsubset hconv
  intro v hv
  have hv' := hHull hv
  simpa [Set.mem_ofPred_eq, q, q0] using hv'

/-- The supporting functional is bounded by `1` on `hull`. -/
private lemma inner_le_one_on_hull (n : ℕ) :
    ∀ v ∈ hull, ⟪circlePoint n, v⟫ ≤ 1 := by
  classical
  let q := circlePoint n
  have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | ⟪q, v⟫ ≤ (1 : ℝ)} := by
    have hIic : Convex ℝ (Set.Iic (1 : ℝ)) := convex_Iic (1 : ℝ)
    simpa [Set.preimage, Set.mem_Iic] using
      (hIic.linear_preimage (innerSL ℝ q).toLinearMap)
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 3) | ⟪q, v⟫ ≤ (1 : ℝ)} := by
    have hIic : IsClosed (Set.Iic (1 : ℝ)) := isClosed_Iic
    simpa [Set.preimage, Set.mem_Iic] using hIic.preimage (innerSL ℝ q).continuous
  have hsubset : generators ⊆ {v : EuclideanSpace ℝ (Fin 3) | ⟪q, v⟫ ≤ (1 : ℝ)} := by
    intro v hv
    rcases hv with hv | hv
    · -- `v ∈ C1`
      have hvball : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        disk_subset_unitBall hv
      have hvnorm : ‖v‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hvball
      have hqnorm : ‖q‖ = 1 := by
        simpa [q] using norm_circlePoint n
      have hinner : ⟪q, v⟫ ≤ ‖q‖ * ‖v‖ := real_inner_le_norm q v
      have hbound : ‖q‖ * ‖v‖ ≤ 1 := by nlinarith [hvnorm, hqnorm]
      exact (le_trans hinner hbound)
    · -- `v ∈ C2`
      rcases hv with ⟨hv0, hv1, _hv2⟩
      have hinner : ⟪q, v⟫ = Real.sqrt (1 - (height n) ^ 2) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, q, hv0, hv1,
          circlePoint, star_trivial]
      have hq0 : Real.sqrt (1 - (height n) ^ 2) < (1 : ℝ) := circlePoint_firstCoord_lt_one n
      have hq0' : ⟪q, v⟫ < (1 : ℝ) := by
        simpa [hinner.symm] using hq0
      exact le_of_lt hq0'
  have hCsubset :
      hull ⊆ {v : EuclideanSpace ℝ (Fin 3) | ⟪q, v⟫ ≤ (1 : ℝ)} :=
    closedConvexHull_min (s := generators) (t := {v | ⟪q, v⟫ ≤ (1 : ℝ)})
      hsubset hconv hclosed
  intro v hv
  have hv' := hCsubset hv
  simpa [Set.mem_ofPred_eq, q] using hv'

/-- Points of `hull` attaining the maximum of the supporting functional are exactly `qₙ`. -/
private lemma eq_circlePoint_of_inner_eq_one (n : ℕ) :
    ∀ v ∈ hull, ⟪circlePoint n, v⟫ = 1 → v = circlePoint n := by
  classical
  intro v hv hinner
  let q := circlePoint n
  let q0 : ℝ := Real.sqrt (1 - (height n) ^ 2)
  have hq0 : q0 < 1 := by
    simpa [q0] using circlePoint_firstCoord_lt_one n
  have hqnorm : ‖q‖ = 1 := by
    simpa [q] using norm_circlePoint n
  have hCeq : hull = closure (convexHull ℝ generators) := by
    simpa [hull] using
      (closedConvexHull_eq_closure_convexHull (𝕜 := ℝ) (s := generators))
  have hv' : v ∈ closure (convexHull ℝ generators) := by
    simpa [hCeq] using hv
  rcases mem_closure_iff_seq_limit.1 hv' with ⟨vseq, hvseq_mem, hvseq_tendsto⟩
  choose t ht u hu w hw hrepr using
    (fun k => mem_convexHull_generators_decomp (v := vseq k) (hvseq_mem k))
  have hC1S : disk ⊆ generators := by
    intro x hx; exact Or.inl hx
  have hC2S : verticalSegment ⊆ generators := by
    intro x hx; exact Or.inr hx
  have huC : ∀ k, u k ∈ hull := by
    intro k
    have hu' : u k ∈ convexHull ℝ generators :=
      (convexHull_mono hC1S) (hu k)
    exact (convexHull_subset_closedConvexHull (𝕜 := ℝ) (s := generators)) hu'
  have hu_inner : ∀ k, ⟪q, u k⟫ ≤ 1 := by
    intro k
    have := inner_le_one_on_hull n (u k) (huC k)
    simpa [q] using this
  have hw_inner : ∀ k, ⟪q, w k⟫ ≤ q0 := by
    intro k
    have := inner_le_firstCoord_on_convexHull_segment n (w k) (hw k)
    simpa [q, q0] using this
  have ht0 : ∀ k, 0 ≤ t k := fun k => (ht k).1
  have ht1 : ∀ k, t k ≤ 1 := fun k => (ht k).2
  have hinner_seq :
      ∀ k, ⟪q, vseq k⟫ ≤ 1 - t k * (1 - q0) := by
    intro k
    have hlin :
        ⟪q, vseq k⟫ =
          (1 - t k) * ⟪q, u k⟫ + t k * ⟪q, w k⟫ := by
      -- expand the inner product of the convex combination
      calc
        ⟪q, vseq k⟫ =
            ⟪q, (1 - t k) • u k + t k • w k⟫ := by simp [hrepr k]
        _ = ⟪q, (1 - t k) • u k⟫ + ⟪q, t k • w k⟫ := by
              simp [inner_add_right]
        _ = (1 - t k) * ⟪q, u k⟫ + t k * ⟪q, w k⟫ := by
              simp [inner_smul_right]
    have h1t : 0 ≤ 1 - t k := by nlinarith [ht1 k]
    nlinarith [hlin, hu_inner k, hw_inner k, ht0 k, h1t]
  have hinner_tendsto :
      Tendsto (fun k => ⟪q, vseq k⟫) atTop (𝓝 (⟪q, v⟫)) := by
    have h := (innerSL ℝ q).continuous.tendsto _ |>.comp hvseq_tendsto
    simpa [Function.comp_def, innerSL_apply_apply, q] using h
  have hinner_tendsto1 : Tendsto (fun k => ⟪q, vseq k⟫) atTop (𝓝 (1 : ℝ)) := by
    simpa [q, hinner] using hinner_tendsto
  have hdiff0 : Tendsto (fun k => 1 - ⟪q, vseq k⟫) atTop (𝓝 ((1 : ℝ) - 1)) := by
    simpa using (tendsto_const_nhds.sub hinner_tendsto1 :
      Tendsto (fun k => (1 : ℝ) - ⟪q, vseq k⟫) atTop (𝓝 ((1 : ℝ) - 1)))
  have hdiff : Tendsto (fun k => 1 - ⟪q, vseq k⟫) atTop (𝓝 (0 : ℝ)) := by
    simpa using hdiff0
  have hdiff' :
      Tendsto (fun k => (1 - ⟪q, vseq k⟫) / (1 - q0)) atTop (𝓝 (0 : ℝ)) := by
    have hmul := (Filter.Tendsto.mul_const (b := (1 - q0)⁻¹) hdiff)
    simpa [div_eq_mul_inv] using hmul
  have ht_le : ∀ k, t k ≤ (1 - ⟪q, vseq k⟫) / (1 - q0) := by
    intro k
    have hpos : 0 < (1 - q0) := by nlinarith [hq0]
    have hineq := hinner_seq k
    -- rearrange the inequality
    have hineq' : t k * (1 - q0) ≤ 1 - ⟪q, vseq k⟫ := by
      nlinarith [hineq]
    have := (le_div_iff₀ hpos).2 hineq'
    simpa using this
  have ht_tendsto : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := t)
      (g := fun _ : ℕ => (0 : ℝ))
      (h := fun k => (1 - ⟪q, vseq k⟫) / (1 - q0))
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ))) hdiff' ?_ ?_
    · intro k; exact ht0 k
    · intro k; exact ht_le k
  have hbound_u : ∀ k, ‖u k‖ ≤ 1 := by
    intro k
    have hHull :
        convexHull ℝ disk ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      convexHull_min disk_subset_unitBall (convex_closedBall (0 : _) 1)
    have hu' : u k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := hHull (hu k)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu'
  have hbound_w : ∀ k, ‖w k‖ ≤ 2 := by
    intro k
    have hHull :
        convexHull ℝ verticalSegment ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 :=
      convexHull_min segment_subset_closedBall_two (convex_closedBall (0 : _) 2)
    have hw' : w k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := hHull (hw k)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw'
  have hdiff_eq : ∀ k, vseq k - u k = t k • (w k - u k) := by
    intro k
    have h1 : (1 - t k) • u k - u k = (-t k) • u k := by
      calc
        (1 - t k) • u k - u k = (1 - t k) • u k - (1 : ℝ) • u k := by simp
        _ = ((1 - t k) - 1) • u k := by
          simpa using (sub_smul (1 - t k) (1 : ℝ) (u k)).symm
        _ = (-t k) • u k := by ring_nf
    calc
      vseq k - u k = (1 - t k) • u k + t k • w k - u k := by
        simp [hrepr k]
      _ = t k • w k + ((1 - t k) • u k - u k) := by
        simp [sub_eq_add_neg, add_assoc, add_comm]
      _ = t k • w k + (-t k) • u k := by simp [h1]
      _ = t k • (w k - u k) := by
        simp [sub_eq_add_neg]
  have hdiff_norm :
      Tendsto (fun k => ‖vseq k - u k‖) atTop (𝓝 (0 : ℝ)) := by
    have hbound : ∀ k, ‖vseq k - u k‖ ≤ t k * 3 := by
      intro k
      have hnorm :
          ‖vseq k - u k‖ = |t k| * ‖w k - u k‖ := by
        simpa [hdiff_eq k] using (norm_smul (t k) (w k - u k))
      have hwu : ‖w k - u k‖ ≤ 3 := by
        have hwu' : ‖w k - u k‖ ≤ ‖w k‖ + ‖u k‖ := norm_sub_le _ _
        have hwub : ‖w k‖ + ‖u k‖ ≤ 3 := by nlinarith [hbound_w k, hbound_u k]
        exact le_trans hwu' hwub
      have hmul : |t k| * ‖w k - u k‖ ≤ |t k| * 3 := by
        exact mul_le_mul_of_nonneg_left hwu (abs_nonneg _)
      have hnorm' : ‖vseq k - u k‖ ≤ |t k| * 3 := by
        simpa [hnorm] using hmul
      have htabs : |t k| = t k := abs_of_nonneg (ht0 k)
      simpa [htabs] using hnorm'
    have ht3 : Tendsto (fun k => t k * (3 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (Filter.Tendsto.mul_const (b := (3 : ℝ)) ht_tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun k => ‖vseq k - u k‖)
      (g := fun _ : ℕ => (0 : ℝ))
      (h := fun k => t k * (3 : ℝ))
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ))) ht3 ?_ ?_
    · intro k; exact norm_nonneg _
    · intro k; exact hbound k
  have huv : Tendsto u atTop (𝓝 v) := by
    -- use `‖u k - v‖ ≤ ‖u k - vseq k‖ + ‖vseq k - v‖`
    have hvseq_norm : Tendsto (fun k => ‖vseq k - v‖) atTop (𝓝 (0 : ℝ)) := by
      exact (tendsto_iff_norm_sub_tendsto_zero).1 hvseq_tendsto
    have hnorm : Tendsto (fun k => ‖u k - v‖) atTop (𝓝 (0 : ℝ)) := by
      have hbound : ∀ k, ‖u k - v‖ ≤ ‖u k - vseq k‖ + ‖vseq k - v‖ := by
        intro k
        have := norm_add_le (u k - vseq k) (vseq k - v)
        -- rewrite `u k - v` as a sum
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      have hleft :
          Tendsto (fun k => ‖u k - vseq k‖ + ‖vseq k - v‖) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun k => ‖u k - vseq k‖) atTop (𝓝 (0 : ℝ)) := by
          simpa [norm_sub_rev] using hdiff_norm
        simpa using h1.add hvseq_norm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (f := fun k => ‖u k - v‖)
        (g := fun _ : ℕ => (0 : ℝ))
        (h := fun k => ‖u k - vseq k‖ + ‖vseq k - v‖)
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ))) hleft ?_ ?_
      · intro k; exact norm_nonneg _
      · intro k; exact hbound k
    exact (tendsto_iff_norm_sub_tendsto_zero).2 hnorm
  have hvC1closure : v ∈ closure (convexHull ℝ disk) := by
    refine mem_closure_of_tendsto huv ?_
    exact Filter.Eventually.of_forall hu
  have hBall :
      closure (convexHull ℝ disk) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    have hHull :
        convexHull ℝ disk ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      convexHull_min disk_subset_unitBall (convex_closedBall (0 : _) 1)
    exact closure_minimal hHull Metric.isClosed_closedBall
  have hvball : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hBall hvC1closure
  have hvnorm : ‖v‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hvball
  have hinner' : ⟪q, v⟫ = ‖q‖ * ‖v‖ := by
    have hineq : ⟪q, v⟫ ≤ ‖q‖ * ‖v‖ := real_inner_le_norm q v
    have hineq' : 1 ≤ ‖q‖ * ‖v‖ := by
      have hqv : (1 : ℝ) = ⟪q, v⟫ := by simpa [q] using hinner.symm
      nlinarith [hineq, hqv]
    have hqv : (1 : ℝ) = ⟪q, v⟫ := by simpa [q] using hinner.symm
    have hqnorm' : ‖q‖ = 1 := hqnorm
    have hvnorm' : ‖v‖ = 1 := by
      have : (1 : ℝ) ≤ ‖v‖ := by nlinarith [hineq', hqnorm']
      exact le_antisymm hvnorm (by nlinarith [this])
    nlinarith [hqv, hqnorm', hvnorm']
  have hcol : (‖v‖ : ℝ) • q = (‖q‖ : ℝ) • v := by
    -- equality case of Cauchy-Schwarz
    have h := (inner_eq_norm_mul_iff_real (x := q) (y := v)).1 hinner'
    simpa [mul_comm] using h
  -- With both norms `1`, we can conclude `v = q`.
  have hvnorm' : ‖v‖ = 1 := by
    have hqv : (1 : ℝ) = ⟪q, v⟫ := by simpa [q] using hinner.symm
    have hineq : ⟪q, v⟫ ≤ ‖q‖ * ‖v‖ := real_inner_le_norm q v
    have hqnorm' : ‖q‖ = 1 := hqnorm
    have : (1 : ℝ) ≤ ‖v‖ := by nlinarith [hineq, hqv, hqnorm']
    exact le_antisymm hvnorm (by nlinarith [this])
  have hqnorm' : ‖q‖ = 1 := hqnorm
  -- simplify the collinearity relation
  have : v = q := by
    simpa [hvnorm', hqnorm'] using hcol.symm
  simpa [q] using this

/-- Each point `qₙ` is an exposed point of `hull`. -/
private lemma circlePoint_mem_exposedPoints (n : ℕ) :
    circlePoint n ∈ (hull).exposedPoints ℝ := by
  classical
  refine (exposed_point_def).2 ?_
  refine ⟨?_, ?_⟩
  · -- `qₙ` belongs to `hull`
    have hqC1 : circlePoint n ∈ disk := circlePoint_mem_disk n
    have hqS : circlePoint n ∈ generators := Or.inl hqC1
    exact (subset_closedConvexHull (𝕜 := ℝ) (s := generators)) hqS
  ·
    -- use the supporting functional `l := innerSL ℝ (qₙ)`
    refine ⟨innerSL ℝ (circlePoint n), ?_⟩
    intro v hv
    have hle : ⟪circlePoint n, v⟫ ≤ 1 :=
      inner_le_one_on_hull n v hv
    have hqeq : (innerSL ℝ (circlePoint n)) (circlePoint n) = (1 : ℝ) := by
      have hqnorm : ‖circlePoint n‖ = 1 := norm_circlePoint n
      -- `inner q q = ‖q‖^2`
      simp [innerSL_apply_apply, hqnorm, inner_self_eq_norm_sq_to_K]
    refine ⟨?_, ?_⟩
    · -- bound by `1`
      simpa [innerSL_apply_apply, hqeq] using hle
    · intro hvge
      have hinner : ⟪circlePoint n, v⟫ = 1 := by
        -- combine `hle` and `hvge`
        have hvge' : (1 : ℝ) ≤ ⟪circlePoint n, v⟫ := by
          simpa [innerSL_apply_apply, hqeq] using hvge
        exact le_antisymm hle hvge'
      exact eq_circlePoint_of_inner_eq_one n v hv hinner

/-- Each point `qₙ` is an extreme point of `hull`. -/
private lemma circlePoint_mem_extremePoints (n : ℕ) :
    circlePoint n ∈ (hull).extremePoints ℝ := by
  exact (exposedPoints_subset_extremePoints (A := hull) (𝕜 := ℝ))
    (circlePoint_mem_exposedPoints n)

/-- The midpoint of the vertical segment is in the closure of the extreme points. -/
private lemma center_mem_closure_extremePoints :
    center ∈ closure ((hull).extremePoints ℝ) := by
  have hmem : ∀ n, circlePoint n ∈ (hull).extremePoints ℝ := by
    intro n
    exact circlePoint_mem_extremePoints n
  exact mem_closure_of_tendsto circlePoint_tendsto_center (Filter.Eventually.of_forall hmem)

end

end DiskSegmentHull

/-- There exists a closed and bounded (hence compact) convex set in Euclidean three-space
whose set of extreme points is not closed. -/
theorem exists_closed_bounded_convex_extremePoints_not_isClosed :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)),
      IsClosed C ∧ Bornology.IsBounded C ∧ Convex ℝ C ∧ ¬ IsClosed (C.extremePoints ℝ) := by
  refine ⟨DiskSegmentHull.hull, ?_, ?_, ?_, ?_⟩
  · exact DiskSegmentHull.hull_closed_bounded_convex.1
  · exact DiskSegmentHull.hull_closed_bounded_convex.2.1
  · exact DiskSegmentHull.hull_closed_bounded_convex.2.2
  · intro hClosed
    have hpClosure : DiskSegmentHull.center ∈ closure ((DiskSegmentHull.hull).extremePoints ℝ) :=
      DiskSegmentHull.center_mem_closure_extremePoints
    have hpMem : DiskSegmentHull.center ∈ (DiskSegmentHull.hull).extremePoints ℝ := by
      -- closedness forces the closure to equal the set itself
      simpa [hClosed.closure_eq] using hpClosure
    exact DiskSegmentHull.center_not_mem_extremePoints hpMem
