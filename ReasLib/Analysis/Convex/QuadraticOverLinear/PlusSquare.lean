/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Legendre
public import ReasLib.Analysis.Convex.QuadraticOverLinear
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.Order.PositiveOrthant
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic perspective with an added square

The extended-real function equals `y² / (2x) + y²` for `x > 0`
and `y ≥ 0`, takes value zero at the origin, and takes positive
infinity elsewhere. It is strictly convex on the open positive
quadrant, which is the relative interior of its effective domain.

Every point of the nonnegative horizontal axis has a subgradient.
The function vanishes along this axis, so it fails essential strict
convexity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 26.
-/

@[expose] public section

namespace ReasLib

/-- The convex function `f(ξ₁, ξ₂) = ξ₂^2 / (2 ξ₁) + ξ₂^2` on `ξ₁ > 0`, `ξ₂ ≥ 0`, extended by
`0` at the origin and by `+∞` elsewhere. -/
noncomputable def quadraticOverLinearPlusSquare : (Fin 2 → ℝ) → EReal := by
  classical
  exact fun x =>
    if 0 < x 0 ∧ 0 ≤ x 1 then
      (((x 1) ^ 2 / (2 * x 0) + (x 1) ^ 2 : ℝ) : EReal)
    else if x = 0 then
      (0 : EReal)
    else
      ⊤

/-- The effective domain is the open-right/nonnegative-upper region
plus the origin, and the function vanishes on the nonnegative `ξ₁`-axis. -/
lemma quadraticOverLinearPlusSquare_domain_and_axis :
    effectiveDomain (Set.univ : Set (Fin 2 → ℝ)) quadraticOverLinearPlusSquare =
        {x | 0 < x 0 ∧ 0 ≤ x 1} ∪ ({0} : Set (Fin 2 → ℝ)) ∧
      Set.EqOn (fun x => (quadraticOverLinearPlusSquare x).toReal)
        (fun _ : Fin 2 → ℝ => (0 : ℝ)) ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0}) := by
  classical
  constructor
  · -- Unfolding the piecewise definition leaves only the finite branch and the exceptional origin.
    ext x
    constructor
    · intro hx
      rw [effectiveDomain_eq] at hx
      rcases hx with ⟨_, hfinite⟩
      by_cases hbranch : 0 < x 0 ∧ 0 ≤ x 1
      · exact Or.inl hbranch
      · by_cases hx0 : x = 0
        · exact Or.inr hx0
        · simp [quadraticOverLinearPlusSquare, hbranch, hx0] at hfinite
    · intro hx
      rcases hx with hbranch | hx0
      · rcases hbranch with ⟨hx0, hx1⟩
        refine ⟨x 1 ^ 2 / (2 * x 0) + x 1 ^ 2, ?_⟩
        constructor
        · exact Set.mem_univ x
        · simpa [quadraticOverLinearPlusSquare, hx0, hx1] using
            (show
                ((((x 1 ^ 2 / (2 * x 0) + x 1 ^ 2 : ℝ)) : EReal)) ≤
                  (((x 1 ^ 2 / (2 * x 0) + x 1 ^ 2 : ℝ) : EReal))
              from le_rfl)
      · rcases hx0 with rfl
        refine ⟨0, ?_⟩
        constructor
        · exact Set.mem_univ 0
        · simp [quadraticOverLinearPlusSquare]
  · intro x hx
    rcases hx with ⟨hx0, hx1⟩
    by_cases hpos : 0 < x 0
    · have hbranch : 0 < x 0 ∧ 0 ≤ x 1 := by
        refine ⟨hpos, ?_⟩
        simp [hx1]
      -- On positive axis points the real formula collapses to zero because `ξ₂ = 0`.
      simp [quadraticOverLinearPlusSquare, hbranch, hx1]
    · have hx0zero : x 0 = 0 := le_antisymm (not_lt.mp hpos) hx0
      have hxEqZero : x = 0 := by
        -- The only nonpositive point on the nonnegative axis is the origin.
        ext i
        fin_cases i <;> simp [hx0zero, hx1]
      -- At the origin we use the exceptional branch `f(0, 0) = 0`.
      simp [quadraticOverLinearPlusSquare, hxEqZero]

/-- On the open positive quadrant, the piecewise function agrees with
its explicit real-valued branch. -/
lemma quadraticOverLinearPlusSquare_of_mem_quadrant
    {x : Fin 2 → ℝ} (hx : x ∈ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1})) :
    quadraticOverLinearPlusSquare x =
      (((x 1 ^ 2 / (2 * x 0) + x 1 ^ 2 : ℝ)) : EReal) := by
  classical
  rcases hx with ⟨hx0, hx1⟩
  have hbranch : 0 < x 0 ∧ 0 ≤ x 1 := ⟨hx0, le_of_lt hx1⟩
  -- Inside the open quadrant the first finite branch is active.
  simp [quadraticOverLinearPlusSquare, hbranch]

/-- The `EReal`-valued function is identically zero on the
nonnegative `ξ₁`-axis. -/
lemma quadraticOverLinearPlusSquare_eq_zero_on_axis
    {x : Fin 2 → ℝ} (hx : x ∈ ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0})) :
    quadraticOverLinearPlusSquare x = (0 : EReal) := by
  classical
  rcases hx with ⟨hx0, hx1⟩
  by_cases hpos : 0 < x 0
  · have hbranch : 0 < x 0 ∧ 0 ≤ x 1 := by
      refine ⟨hpos, ?_⟩
      simp [hx1]
    -- Positive axis points again lie in the first finite branch, where `ξ₂ = 0`.
    simp [quadraticOverLinearPlusSquare, hbranch, hx1]
  · have hx0zero : x 0 = 0 := le_antisymm (not_lt.mp hpos) hx0
    have hxEqZero : x = 0 := by
      -- The only nonpositive point on the nonnegative axis is the origin.
      ext i
      fin_cases i <;> simp [hx0zero, hx1]
    -- At the origin the exceptional branch gives the value zero.
    simp [quadraticOverLinearPlusSquare, hxEqZero]

/-- The function is globally nonnegative, so the zero covector can
support it at every axis point where the value is zero. -/
private lemma quadraticOverLinearPlusSquare_nonnegative
    (x : Fin 2 → ℝ) :
    (0 : EReal) ≤ quadraticOverLinearPlusSquare x := by
  classical
  by_cases hbranch : 0 < x 0 ∧ 0 ≤ x 1
  · rcases hbranch with ⟨hx0, _hx1⟩
    have hbranch' : 0 < x 0 ∧ 0 ≤ x 1 := ⟨hx0, _hx1⟩
    have hquad : 0 ≤ x 1 ^ 2 / (2 * x 0) := by
      have hden : 0 < 2 * x 0 := by positivity
      exact div_nonneg (sq_nonneg _) hden.le
    have hsq : 0 ≤ x 1 ^ 2 := sq_nonneg _
    have hsum : 0 ≤ x 1 ^ 2 / (2 * x 0) + x 1 ^ 2 := add_nonneg hquad hsq
    have hsumE :
        (0 : EReal) ≤ (((x 1 ^ 2 / (2 * x 0) + x 1 ^ 2 : ℝ)) : EReal) := by
      exact_mod_cast hsum
    simpa [quadraticOverLinearPlusSquare, hbranch'] using hsumE
  · by_cases hx0 : x = 0
    · simp [quadraticOverLinearPlusSquare, hx0]
    · rw [quadraticOverLinearPlusSquare, ite_eq_right hbranch, ite_eq_right hx0]
      simp

/-- The ordinary interior of the explicit domain
`{ξ₁ > 0, ξ₂ ≥ 0} ∪ {0}` is the open positive quadrant. -/
lemma interior_rightUpperRegion_union_origin :
    interior ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 ≤ x 1} ∪ ({0} : Set (Fin 2 → ℝ))) =
      ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) := by
  let D : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 ≤ x 1} ∪ ({0} : Set (Fin 2 → ℝ))
  ext x
  constructor
  · intro hx
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (i := (0 : Fin 2))
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (i := (1 : Fin 2))
    have hsubset0 : D ⊆ {y : Fin 2 → ℝ | 0 ≤ y 0} := by
      intro y hy
      rcases hy with hy | rfl
      · exact le_of_lt hy.1
      · simp
    have hsubset1 : D ⊆ {y : Fin 2 → ℝ | 0 ≤ y 1} := by
      intro y hy
      rcases hy with hy | rfl
      · exact hy.2
      · simp
    have hx0 : x ∈ interior ({y : Fin 2 → ℝ | 0 ≤ y 0}) := interior_mono hsubset0 hx
    have hx1 : x ∈ interior ({y : Fin 2 → ℝ | 0 ≤ y 1}) := interior_mono hsubset1 hx
    have hsurj0 : Function.Surjective p0 := by
      intro r
      refine ⟨![r, 0], ?_⟩
      simp [p0]
    have hsurj1 : Function.Surjective p1 := by
      intro r
      refine ⟨![0, r], ?_⟩
      simp [p1]
    have hInt0 : interior ({y : Fin 2 → ℝ | 0 ≤ y 0}) = {y : Fin 2 → ℝ | 0 < y 0} := by
      change interior (p0 ⁻¹' Set.Ici (0 : ℝ)) = p0 ⁻¹' Set.Ioi 0
      rw [p0.interior_preimage hsurj0, interior_Ici]
    have hInt1 : interior ({y : Fin 2 → ℝ | 0 ≤ y 1}) = {y : Fin 2 → ℝ | 0 < y 1} := by
      change interior (p1 ⁻¹' Set.Ici (0 : ℝ)) = p1 ⁻¹' Set.Ioi 0
      rw [p1.interior_preimage hsurj1, interior_Ici]
    constructor
    · rw [hInt0] at hx0
      simpa using hx0
    · rw [hInt1] at hx1
      simpa using hx1
  · intro hx
    have hOpen : IsOpen ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) :=
      by simpa only [Fin.forall_fin_two] using (isOpen_posOrthant (n := 2))
    have hSubset : ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) ⊆ D := by
      intro y hy
      exact Or.inl ⟨hy.1, le_of_lt hy.2⟩
    exact mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (hOpen.mem_nhds hx) hSubset)

/-- The explicit domain `{ξ₁ > 0, ξ₂ ≥ 0} ∪ {0}` has relative
interior equal to the open positive quadrant. -/
private lemma relativeInterior_rightUpperRegion_union_origin :
    euclideanRelativeInterior_fin 2
        ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 ≤ x 1} ∪ ({0} : Set (Fin 2 → ℝ))) =
      ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) := by
  let D : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 ≤ x 1} ∪ ({0} : Set (Fin 2 → ℝ))
  have hInt : interior D = ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) := interior_rightUpperRegion_union_origin
  have hne : (interior D).Nonempty := by
    rw [hInt]
    exact ⟨![1, 1], by norm_num⟩
  have hspan : affineSpan ℝ D = ⊤ := by
    apply top_unique
    rw [← isOpen_interior.affineSpan_eq_top hne]
    exact affineSpan_mono ℝ interior_subset
  rw [euclideanRelativeInterior_fin_eq_intrinsicInterior,
    intrinsicInterior_eq_interior_of_affineSpan_eq_top ℝ D hspan]
  exact hInt

/-- The relative interior of the effective domain is exactly the open
positive quadrant. -/
private lemma relativeInterior_domain_quadraticOverLinearPlusSquare :
    euclideanRelativeInterior_fin 2
        (effectiveDomain (Set.univ : Set (Fin 2 → ℝ)) quadraticOverLinearPlusSquare) =
      ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) := by
  rcases quadraticOverLinearPlusSquare_domain_and_axis with ⟨hdom, _haxis⟩
  -- After rewriting the explicit domain, `simp` computes the transported relative interior.
  simpa [hdom] using relativeInterior_rightUpperRegion_union_origin

/-- On the open positive quadrant, the real branch of the quadratic perspective plus the
square is strictly convex. -/
private lemma strictConvexOn_quadraticOverLinearPlusSquare :
    StrictConvexOn ℝ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1})
      (fun x => (quadraticOverLinearPlusSquare x).toReal) := by
  have hconv : Convex ℝ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) := by
    simpa only [Fin.forall_fin_two] using (convex_posOrthant (n := 2))
  refine ⟨hconv, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let z : Fin 2 → ℝ := a • x + b • y
  have hz : z ∈ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) :=
    hconv hx hy ha.le hb.le hab
  have hxReal :
      (quadraticOverLinearPlusSquare x).toReal =
        x 1 ^ 2 / (2 * x 0) + x 1 ^ 2 := by
    -- On the open quadrant the `EReal` function agrees with its finite real branch.
    simpa only [EReal.toReal_coe] using congrArg EReal.toReal
      (quadraticOverLinearPlusSquare_of_mem_quadrant hx)
  have hyReal :
      (quadraticOverLinearPlusSquare y).toReal =
        y 1 ^ 2 / (2 * y 0) + y 1 ^ 2 := by
    -- The same branch computation applies at the second endpoint.
    simpa only [EReal.toReal_coe] using congrArg EReal.toReal
      (quadraticOverLinearPlusSquare_of_mem_quadrant hy)
  have hzReal :
      (quadraticOverLinearPlusSquare z).toReal =
        z 1 ^ 2 / (2 * z 0) + z 1 ^ 2 := by
    -- The convex combination stays in the open quadrant, so the midpoint uses the same branch.
    simpa only [EReal.toReal_coe] using congrArg EReal.toReal
      (quadraticOverLinearPlusSquare_of_mem_quadrant hz)
  by_cases hsecond : x 1 = y 1
  · have hfirst : x 0 ≠ y 0 := by
      intro h0
      apply hxy
      ext i
      fin_cases i
      · simpa using h0
      · simp [hsecond]
    have hz1 : z 1 = x 1 := by
      calc
        z 1 = a * x 1 + b * y 1 := by
          simp [z, smul_eq_mul]
        _ = a * x 1 + b * x 1 := by rw [hsecond]
        _ = (a + b) * x 1 := by ring
        _ = x 1 := by rw [hab]; ring
    have hquad :
        z 1 ^ 2 / (2 * z 0) <
          a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0)) := by
      rcases hx with ⟨hx0, hx1⟩
      rcases hy with ⟨hy0, _hy1⟩
      -- When the second coordinates agree, strictness comes from the `ξ₁`-dependence alone.
      have hinv := (strictConvexOn_zpow (m := -1) (by decide) (by decide)).2
        (show x 0 ∈ Set.Ioi 0 from hx0) (show y 0 ∈ Set.Ioi 0 from hy0) hfirst ha hb hab
      rw [hz1, ← hsecond]
      change x 1 ^ 2 / (2 * (a * x 0 + b * y 0)) <
        a * (x 1 ^ 2 / (2 * x 0)) + b * (x 1 ^ 2 / (2 * y 0))
      simp only [zpow_neg_one, smul_eq_mul] at hinv
      have hz0 : 0 < a * x 0 + b * y 0 := add_pos (mul_pos ha hx0) (mul_pos hb hy0)
      calc
        x 1 ^ 2 / (2 * (a * x 0 + b * y 0)) =
            (x 1 ^ 2 / 2) * (a * x 0 + b * y 0)⁻¹ := by
          field_simp [hz0.ne']
        _ < (x 1 ^ 2 / 2) * (a * (x 0)⁻¹ + b * (y 0)⁻¹) :=
          mul_lt_mul_of_pos_left hinv (by positivity)
        _ = a * (x 1 ^ 2 / (2 * x 0)) + b * (x 1 ^ 2 / (2 * y 0)) := by
          field_simp [hx0.ne', hy0.ne']
    change (quadraticOverLinearPlusSquare z).toReal <
        a * (quadraticOverLinearPlusSquare x).toReal +
          b * (quadraticOverLinearPlusSquare y).toReal
    have hyReal' :
        (quadraticOverLinearPlusSquare y).toReal =
          y 1 ^ 2 / (2 * y 0) + x 1 ^ 2 := by
      rw [hsecond]
      exact hyReal
    have hzReal' :
        (quadraticOverLinearPlusSquare z).toReal =
          z 1 ^ 2 / (2 * z 0) + x 1 ^ 2 := by
      simpa [hz1] using hzReal
    rw [hxReal, hyReal', hzReal']
    have hright :
        a * (x 1 ^ 2 / (2 * x 0) + x 1 ^ 2) +
            b * (y 1 ^ 2 / (2 * y 0) + x 1 ^ 2) =
          (a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0))) + x 1 ^ 2 := by
      calc
        a * (x 1 ^ 2 / (2 * x 0) + x 1 ^ 2) +
            b * (y 1 ^ 2 / (2 * y 0) + x 1 ^ 2) =
          (a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0))) +
            (a + b) * x 1 ^ 2 := by
              ring
        _ =
          (a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0))) + x 1 ^ 2 := by
            rw [hab]
            ring
    rw [hright]
    simpa [add_comm, add_left_comm, add_assoc] using
      add_lt_add_right hquad (x 1 ^ 2)
  · have hsq :
        z 1 ^ 2 < a * x 1 ^ 2 + b * y 1 ^ 2 := by
      -- When the second coordinates differ, the square term supplies the strict inequality.
      simpa [z, smul_eq_mul] using
        ((Even.strictConvexOn_pow (n := 2) (by decide) (by decide)).2
          (Set.mem_univ (x 1)) (Set.mem_univ (y 1)) hsecond ha hb hab)
    have hquad :
        z 1 ^ 2 / (2 * z 0) ≤
          a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0)) :=
      by
        simpa [z, smul_eq_mul] using
          convexOn_quadraticOverLinear_pos.2 (show 0 < x 0 from hx.1)
            (show 0 < y 0 from hy.1) ha.le hb.le hab
    change (quadraticOverLinearPlusSquare z).toReal <
        a * (quadraticOverLinearPlusSquare x).toReal +
          b * (quadraticOverLinearPlusSquare y).toReal
    rw [hxReal, hyReal, hzReal]
    linarith

/-- Every point on the nonnegative `ξ₁`-axis has the zero covector as
a subgradient, so the whole axis lies in `dom ∂ f`. -/
private lemma axis_subset_supportDomain_quadraticOverLinearPlusSquare :
    ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0}) ⊆ {x | subgradientInequalitySet quadraticOverLinearPlusSquare x ≠ ∅} := by
  intro x hx
  have hxVal : quadraticOverLinearPlusSquare x = (0 : EReal) :=
    quadraticOverLinearPlusSquare_eq_zero_on_axis hx
  have hzero :
      (0 : Module.Dual ℝ (Fin 2 → ℝ)) ∈
        subgradientInequalitySet quadraticOverLinearPlusSquare x := by
    rw [mem_subgradientInequalitySet]
    intro z
    -- Global nonnegativity rewrites exactly to the subgradient inequality with zero slope.
    simpa [hxVal] using quadraticOverLinearPlusSquare_nonnegative z
  have hnonempty :
      Set.Nonempty (subgradientInequalitySet quadraticOverLinearPlusSquare x) := ⟨0, hzero⟩
  exact hnonempty.ne_empty

/-- The nonnegative `ξ₁`-axis is a convex set. -/
private lemma convex_nonnegativeFirstAxis :
    Convex ℝ ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0}) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  constructor
  · -- The first coordinate is a nonnegative convex combination of nonnegative numbers.
    have : 0 ≤ a * x 0 + b * y 0 := by
      exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    simpa [smul_eq_mul] using this
  · -- The second coordinate stays zero because both endpoints already lie on the axis.
    simp [hx1, hy1, smul_eq_mul]

/-- The axis lies in `dom ∂ f` but the function is constant there, so
it cannot be essentially strictly convex. -/
private lemma not_essentiallyStrictlyConvex_quadraticOverLinearPlusSquare :
    ¬ IsEssentiallyStrictlyConvex quadraticOverLinearPlusSquare := by
  intro hEss
  have hAxisSubset :
      ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0}) ⊆
        {x | subgradientInequalitySet quadraticOverLinearPlusSquare x ≠ ∅} :=
    axis_subset_supportDomain_quadraticOverLinearPlusSquare
  have hstrictAxis :
      StrictConvexOn ℝ ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0})
        (fun x => (quadraticOverLinearPlusSquare x).toReal) :=
    hEss.2 hAxisSubset convex_nonnegativeFirstAxis
  have hx : (0 : Fin 2 → ℝ) ∈ ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0}) := by
    simp
  let y : Fin 2 → ℝ := ![1, 0]
  have hy : y ∈ ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0}) := by
    simp [y]
  have hxy : (0 : Fin 2 → ℝ) ≠ y := by
    intro hEq
    have hcoord := congrArg (fun z : Fin 2 → ℝ => z 0) hEq
    simp [y] at hcoord
  have hlt :=
    hstrictAxis.2 hx hy hxy
      (show 0 < (1 / 2 : ℝ) by norm_num)
      (show 0 < (1 / 2 : ℝ) by norm_num)
      (by norm_num)
  -- Evaluating the strict-convexity inequality on two axis points reduces to `0 < 0`.
  have hmid := convex_nonnegativeFirstAxis hx hy
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)
  change (quadraticOverLinearPlusSquare ((1 / 2 : ℝ) • (0 : Fin 2 → ℝ) + (1 / 2 : ℝ) • y)).toReal <
    (1 / 2 : ℝ) * (quadraticOverLinearPlusSquare 0).toReal +
      (1 / 2 : ℝ) * (quadraticOverLinearPlusSquare y).toReal at hlt
  rw [quadraticOverLinearPlusSquare_eq_zero_on_axis hx,
    quadraticOverLinearPlusSquare_eq_zero_on_axis hy,
    quadraticOverLinearPlusSquare_eq_zero_on_axis hmid] at hlt
  simp at hlt

/-- The function
`f(ξ₁, ξ₂) = ξ₂^2 / (2 ξ₁) + ξ₂^2` for `ξ₁ > 0`, `ξ₂ ≥ 0`, with `f(0, 0) = 0` and `f = +∞`
otherwise, is strictly convex on `ri (dom f)`, and this relative interior is the open positive
quadrant of `ℝ²`; moreover, the nonnegative `ξ₁`-axis lies in `dom ∂ f`, `f` is constant there,
and therefore `f` is not essentially strictly convex. -/
theorem quadraticOverLinearPlusSquare_strict_on_ri :
    euclideanRelativeInterior_fin 2
        (effectiveDomain (Set.univ : Set (Fin 2 → ℝ)) quadraticOverLinearPlusSquare) =
      ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) ∧
      StrictConvexOn ℝ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1})
        (fun x => (quadraticOverLinearPlusSquare x).toReal) ∧
      ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0}) ⊆ {x | subgradientInequalitySet quadraticOverLinearPlusSquare x ≠ ∅} ∧
      Set.EqOn (fun x => (quadraticOverLinearPlusSquare x).toReal)
        (fun _ : Fin 2 → ℝ => (0 : ℝ)) ({x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 1 = 0}) ∧
      ¬ IsEssentiallyStrictlyConvex quadraticOverLinearPlusSquare := by
  rcases quadraticOverLinearPlusSquare_domain_and_axis with ⟨_hdom, haxisEqOn⟩
  constructor
  · -- The explicit domain computation identifies the relative interior with the open quadrant.
    exact relativeInterior_domain_quadraticOverLinearPlusSquare
  constructor
  · -- Strict convexity on that relative interior follows from the two-case Jensen argument.
    exact strictConvexOn_quadraticOverLinearPlusSquare
  constructor
  · -- The zero covector shows the whole nonnegative axis lies in `dom ∂ f`.
    exact axis_subset_supportDomain_quadraticOverLinearPlusSquare
  constructor
  · -- The axis restriction is constant because every axis value equals zero.
    exact haxisEqOn
  · -- Since the axis lies in `dom ∂ f`, this constant restriction rules out essential strictness.
    exact not_essentiallyStrictlyConvex_quadraticOverLinearPlusSquare

end ReasLib
