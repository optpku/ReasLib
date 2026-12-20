/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.QuadraticOverLinear.PlusSquare
public import ReasLib.Analysis.Calculus.Gradient.Coordinate
import ReasLib.Analysis.Convex.QuadraticOverLinear.BoundaryLimits
import ReasLib.Analysis.Convex.FunctionClosure.Segment
import ReasLib.Analysis.Convex.TopExtension
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Order.PositiveOrthant
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic perspective with a negative square-root term

The extended-real function equals `y² / (2x) - 2√y` for `x > 0`
and `y ≥ 0`, takes value zero at the origin, and takes positive
infinity elsewhere. It is proper, convex, and lower semicontinuous.
Its effective domain has the open positive quadrant as its interior.

On that quadrant the function has an explicit gradient, and its
subgradient set is the singleton consisting of the corresponding
linear functional.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 26.
-/

@[expose] public section

namespace ReasLib.QuadraticOverLinearMinusSqrt

open Set
open scoped Topology

private abbrev quadrant : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
private abbrev nonnegativeAxis : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 1 = 0}

private theorem quadrant_eq_orthant : quadrant = {x | ∀ i : Fin 2, 0 < x i} := by
  ext x
  constructor
  · rintro ⟨h₀, h₁⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro h
    exact ⟨h 0, h 1⟩

private theorem quadrant_open : IsOpen quadrant := by
  rw [quadrant_eq_orthant]
  exact isOpen_posOrthant

private theorem quadrant_convex : Convex ℝ quadrant := by
  rw [quadrant_eq_orthant]
  exact convex_posOrthant

/-- The real-valued branch of `f(ξ₁, ξ₂) = ξ₂^2 / (2 ξ₁) - 2 √ξ₂` used on the open positive
quadrant. -/
noncomputable def interiorValue (x : Fin 2 → ℝ) : ℝ :=
  x 1 ^ 2 / (2 * x 0) - 2 * Real.sqrt (x 1)

/-- The explicit gradient map of `interiorValue` on the open positive quadrant,
written in the coordinates `(ξ₁*, ξ₂*)`. -/
noncomputable def gradient : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun x => ![
    -((x 1) ^ 2 / (2 * (x 0) ^ 2)),
    x 1 / x 0 - 1 / Real.sqrt (x 1)
  ]

/-- The extended-real function with branch `x₁² / (2 x₀) - 2 √x₁` for
`x₀ > 0` and `x₁ ≥ 0`, value zero at the origin, and value `+∞` elsewhere.
It vanishes on the nonnegative horizontal axis. -/
noncomputable def primal : (Fin 2 → ℝ) → EReal := by
  classical
  exact fun x =>
    if 0 < x 0 ∧ 0 ≤ x 1 then (interiorValue x : EReal)
    else if x = 0 then 0
    else ⊤

private theorem primal_on_quadrant {x : Fin 2 → ℝ} (hx : x ∈ quadrant) :
    primal x = (interiorValue x : EReal) := by
  simp [primal, hx.1, hx.2.le]

private lemma primal_on_axis
    {x : Fin 2 → ℝ} (hx : x ∈ nonnegativeAxis) :
    primal x = (0 : EReal) := by
  classical
  rcases hx with ⟨hx0, hx1⟩
  by_cases hpos : 0 < x 0
  · have hbranch : 0 < x 0 ∧ 0 ≤ x 1 := by
      refine ⟨hpos, ?_⟩
      simp [hx1]
    -- Positive axis points lie in the finite branch, where `ξ₂ = 0` collapses the value to `0`.
    simp [primal, interiorValue, hbranch, hx1]
  · have hx0zero : x 0 = 0 := le_antisymm (not_lt.mp hpos) hx0
    have hxEqZero : x = 0 := by
      -- The only nonpositive point on the nonnegative axis is the origin.
      ext i
      fin_cases i <;> simp [hx0zero, hx1]
    -- At the origin the exceptional branch again gives value `0`.
    simp [primal, hxEqZero]

private theorem primal_domain :
    effectiveDomain (Set.univ : Set (Fin 2 → ℝ)) primal =
      {x | 0 < x 0 ∧ 0 ≤ x 1} ∪ ({0} : Set (Fin 2 → ℝ)) := by
  classical
  ext x
  rw [effectiveDomain_eq]
  by_cases h : 0 < x 0 ∧ 0 ≤ x 1
  · simp [primal, h, EReal.coe_lt_top]
  · by_cases hz : x = 0 <;> simp [primal, h, hz]

private noncomputable def openQuadrantExtension (x : Fin 2 → ℝ) : EReal := by
  classical
  exact @ite EReal (x ∈ quadrant) (Classical.propDecidable _) (interiorValue x : EReal) ⊤

private theorem openQuadrantExtension_eq_top_of_notMem {x : Fin 2 → ℝ}
    (hx : x ∉ quadrant) : openQuadrantExtension x = ⊤ := by
  classical
  simp [openQuadrantExtension, hx]

private theorem openQuadrantExtension_domain :
    effectiveDomain Set.univ openQuadrantExtension = quadrant :=
  effectiveDomain_univ_if_top quadrant interiorValue

private theorem openQuadrantExtension_proper :
    ProperConvexFunctionOn Set.univ openQuadrantExtension := by
  classical
  have hpersp := convexOn_quadraticOverLinear_pos.subset
    (fun _ (hx : _ ∈ quadrant) => hx.1) quadrant_convex
  have hsqrt : ConcaveOn ℝ quadrant (fun x : Fin 2 → ℝ => Real.sqrt (x 1)) :=
    (Real.strictConcaveOn_sqrt.concaveOn.comp_linearMap (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).subset
      (fun _ (hx : _ ∈ quadrant) => hx.2.le) quadrant_convex
  have hc : ConvexOn ℝ quadrant interiorValue := by
    change ConvexOn ℝ quadrant (fun x => x 1 ^ 2 / (2 * x 0) - 2 * Real.sqrt (x 1))
    simpa [Pi.sub_def, Pi.smul_apply, smul_eq_mul] using
      hpersp.sub (ConcaveOn.smul (show 0 ≤ (2 : ℝ) by norm_num) hsqrt)
  refine ⟨convexFunctionOn_univ_if_top hc, ⟨(![1, 1], interiorValue ![1, 1]), ?_⟩, ?_⟩
  · exact mem_epigraph_univ_iff.mpr (by simp [openQuadrantExtension, quadrant])
  · intro x _
    by_cases hx : x ∈ quadrant <;> simp [openQuadrantExtension, hx]

private lemma basepoint_mem_relativeInterior
    {x : Fin 2 → ℝ} (hx : x ∈ quadrant) :
    (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm x ∈
      euclideanRelativeInterior 2
        (((fun z : EuclideanSpace ℝ (Fin 2) => (z : Fin 2 → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin 2 → ℝ))
            openQuadrantExtension)) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    ((fun z : EuclideanSpace ℝ (Fin 2) => (z : Fin 2 → ℝ)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin 2 → ℝ))
        openQuadrantExtension)
  have hCopen : IsOpen C := by
    -- After identifying the effective domain, the theorem-side set is an open preimage.
    dsimp only [C]
    rw [openQuadrantExtension_domain]
    exact quadrant_open.preimage (by fun_prop)
  have hxC : (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm x ∈ C := by
    -- The transported point lies in the preimage because its coordinate representative is `x`.
    change
      (((EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm x :
          EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ) ∈
        effectiveDomain (Set.univ : Set (Fin 2 → ℝ))
          openQuadrantExtension
    simpa [openQuadrantExtension_domain] using hx
  have hCne : C.Nonempty := ⟨(EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm x, hxC⟩
  have hspanC : affineSpan ℝ C = ⊤ := hCopen.affineSpan_eq_top hCne
  have hriC : euclideanRelativeInterior 2 C = interior C := by
    -- Open nonempty subsets of `ℝ²` are full-dimensional, so their relative interior is ordinary
    -- interior.
    apply euclideanRelativeInterior_eq_interior_of_affineSpan_eq_univ (n := 2) (C := C)
    simp [hspanC]
  have hxInt : (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm x ∈ interior C := by
    exact mem_interior_iff_mem_nhds.2 (hCopen.mem_nhds hxC)
  simpa [C, hriC] using hxInt

private lemma segment_basepoint_coords
    (x : Fin 2 → ℝ) (t : ℝ) :
    ((((1 - t) • (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm (![1, 1] : Fin 2 → ℝ) +
        t • (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm x :
          EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ) =
        ![1 - t + t * x 0, 1 - t + t * x 1]) ∧
      ((((1 - t) • (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm (x + ![1, 1]) +
          t • (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm x :
            EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ) =
          ![x 0 + (1 - t), x 1 + (1 - t)]) ∧
      ((((1 - t) • (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm (x + ![1, 0]) +
          t • (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm x :
            EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ) =
          ![x 0 + (1 - t), x 1]) := by
  constructor
  · -- The fixed basepoint `![1, 1]` contributes `1 - t` to each coordinate.
    ext i
    fin_cases i
    · change (1 - t) * 1 + t * x 0 = 1 - t + t * x 0
      ring
    · change (1 - t) * 1 + t * x 1 = 1 - t + t * x 1
      ring
  constructor
  · -- Translating the basepoint by `x` makes the segment add `1 - t` coordinatewise.
    ext i
    fin_cases i
    · change (1 - t) * (x 0 + 1) + t * x 0 = x 0 + (1 - t)
      ring
    · change (1 - t) * (x 1 + 1) + t * x 1 = x 1 + (1 - t)
      ring
  · -- Translating by `![1, 0]` perturbs only the first coordinate.
    ext i
    fin_cases i
    · change (1 - t) * (x 0 + 1) + t * x 0 = x 0 + (1 - t)
      ring
    · have htail : Matrix.vecHead (Matrix.vecTail x) = x 1 := rfl
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, htail]
      ring

private lemma closure_eq_zero_on_axis
    {x : Fin 2 → ℝ} (hx : x ∈ nonnegativeAxis) :
    convexFunctionClosure openQuadrantExtension x = (0 : EReal) := by
  have hproperExt := openQuadrantExtension_proper
  let e := EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)
  let x0E : EuclideanSpace ℝ (Fin 2) := e.symm (x + ![1, 1])
  let yE : EuclideanSpace ℝ (Fin 2) := e.symm x
  have hx0Open : x + ![1, 1] ∈ quadrant := by
    rcases hx with ⟨hx0, hx1⟩
    constructor
    · simpa using add_pos_of_nonneg_of_pos hx0 (show (0 : ℝ) < 1 by norm_num)
    · simp [hx1]
  have hx0ri :
      x0E ∈
        euclideanRelativeInterior 2
          (((fun z : EuclideanSpace ℝ (Fin 2) => (z : Fin 2 → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin 2 → ℝ))
              openQuadrantExtension)) :=
    by simpa [x0E, e] using
      basepoint_mem_relativeInterior hx0Open
  have hlim :=
    ((convexFunctionClosure_eq_limit_along_segment
      (f := openQuadrantExtension) (x := x0E) hx0ri).1
      hproperExt yE)
  have haxisLim :
      Filter.Tendsto
        (fun t : ℝ =>
          (((((1 - t) ^ 2 / (2 * (x 0 + (1 - t))) - 2 * Real.sqrt (1 - t) : ℝ))) : EReal))
        (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (0 : EReal)) :=
    QuadraticOverLinear.tendsto_minusSqrt_on_horizontalAxis hx.1
  have hEventuallyEq :
      Filter.EventuallyEq (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)))
        (fun t : ℝ =>
          openQuadrantExtension
            ((((1 - t) • x0E + t • yE : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ)))
        (fun t : ℝ =>
          (((((1 - t) ^ 2 / (2 * (x 0 + (1 - t))) - 2 * Real.sqrt (1 - t) : ℝ))) : EReal)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases
        segment_basepoint_coords x t with
      ⟨_hFixed, hAxis, _hVertical⟩
    have hpos : 0 < x 0 + (1 - t) ∧ 0 < 1 - t := by
      constructor
      · have : 0 < 1 - t := sub_pos.mpr ht
        linarith [hx.1]
      · exact sub_pos.mpr ht
    have hAxisMem : ![x 0 + (1 - t), 1 - t] ∈ quadrant := by
      simpa [quadrant, hx.2] using hpos
    -- Along the axis segment the indicator vanishes and only the real interiorValue remains.
    rw [hAxis]
    simp [openQuadrantExtension, hAxisMem, interiorValue, hx.2]
  -- The rewritten segment has the explicit one-variable limit `0`, so the closure value is `0`.
  exact tendsto_nhds_unique (hlim.congr' hEventuallyEq) haxisLim

private lemma closure_eq_top_outside_quadrant
    {x : Fin 2 → ℝ} (hx : x 0 < 0 ∨ x 1 < 0) :
    convexFunctionClosure openQuadrantExtension x = (⊤ : EReal) := by
  have hproperExt := openQuadrantExtension_proper
  let e := EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)
  let x0E : EuclideanSpace ℝ (Fin 2) := e.symm (![1, 1] : Fin 2 → ℝ)
  let yE : EuclideanSpace ℝ (Fin 2) := e.symm x
  have hx0ri :
      x0E ∈
        euclideanRelativeInterior 2
          (((fun z : EuclideanSpace ℝ (Fin 2) => (z : Fin 2 → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin 2 → ℝ))
              openQuadrantExtension)) := by
    simpa [x0E, e] using
      basepoint_mem_relativeInterior
        (by simp [quadrant])
  have hlim :=
    ((convexFunctionClosure_eq_limit_along_segment
      (f := openQuadrantExtension) (x := x0E) hx0ri).1
      hproperExt yE)
  have hEventNeg :
      ∀ i : Fin 2, x i < 0 →
        ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), 1 - t + t * x i < 0 := by
    intro i hi
    have hcont : ContinuousWithinAt (fun t : ℝ => 1 - t + t * x i) (Set.Iio (1 : ℝ)) 1 := by
      exact (continuousWithinAt_const.sub continuousWithinAt_id).add
        (continuousWithinAt_id.mul continuousWithinAt_const)
    have htend :
        Filter.Tendsto (fun t : ℝ => 1 - t + t * x i)
          (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds (x i)) := by
      simpa using hcont.tendsto
    have hopen : {s : ℝ | s < 0} ∈ nhds (x i) := by
      exact (isOpen_lt continuous_id continuous_const).mem_nhds hi
    exact Filter.mem_of_superset (htend hopen) (by intro t ht; simpa using ht)
  have hEventuallyEq :
      Filter.EventuallyEq (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)))
        (fun t : ℝ =>
          openQuadrantExtension
            ((((1 - t) • x0E + t • yE : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ)))
        (fun _ : ℝ => (⊤ : EReal)) := by
    rcases hx with hx0 | hx1
    · filter_upwards [hEventNeg 0 hx0] with t ht
      rcases
          segment_basepoint_coords x t with
        ⟨hFixed, _hAxis, _hVertical⟩
      let v : Fin 2 → ℝ := ![1 - t + t * x 0, 1 - t + t * x 1]
      have hnotMem : v ∉ quadrant := by
        intro hv
        exact (not_lt_of_ge hv.1.le) ht
      rw [hFixed]
      exact openQuadrantExtension_eq_top_of_notMem hnotMem
    · filter_upwards [hEventNeg 1 hx1] with t ht
      rcases
          segment_basepoint_coords x t with
        ⟨hFixed, _hAxis, _hVertical⟩
      let v : Fin 2 → ℝ := ![1 - t + t * x 0, 1 - t + t * x 1]
      have hnotMem : v ∉ quadrant := by
        intro hv
        exact (not_lt_of_ge hv.2.le) ht
      rw [hFixed]
      exact openQuadrantExtension_eq_top_of_notMem hnotMem
  have htopLim :
      Filter.Tendsto (fun _ : ℝ => (⊤ : EReal))
        (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (⊤ : EReal)) := by
    simpa using tendsto_const_nhds
  -- The closure-limit theorem and the eventual-`⊤` rewrite identify the boundary value as `+∞`.
  exact tendsto_nhds_unique (hlim.congr' hEventuallyEq) htopLim

private lemma closure_eq_top_on_verticalAxis
    {x : Fin 2 → ℝ} (hx : x 0 = 0 ∧ 0 < x 1) :
    convexFunctionClosure openQuadrantExtension x = (⊤ : EReal) := by
  have hproperExt := openQuadrantExtension_proper
  let e := EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)
  let x0E : EuclideanSpace ℝ (Fin 2) := e.symm (x + ![1, 0])
  let yE : EuclideanSpace ℝ (Fin 2) := e.symm x
  have hx0Open : x + ![1, 0] ∈ quadrant := by
    constructor <;> simp [hx.1, hx.2]
  have hx0ri :
      x0E ∈
        euclideanRelativeInterior 2
          (((fun z : EuclideanSpace ℝ (Fin 2) => (z : Fin 2 → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin 2 → ℝ))
              openQuadrantExtension)) :=
    by simpa [x0E, e] using
      basepoint_mem_relativeInterior hx0Open
  have hlim :=
    ((convexFunctionClosure_eq_limit_along_segment
      (f := openQuadrantExtension) (x := x0E) hx0ri).1
      hproperExt yE)
  have hverticalLim :
      Filter.Tendsto
        (fun t : ℝ => ((((x 1 ^ 2 / (2 * (1 - t)) - 2 * Real.sqrt (x 1) : ℝ))) : EReal))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (⊤ : EReal)) :=
    QuadraticOverLinear.tendsto_minusSqrt_on_verticalAxis hx.2
  have hEventuallyEq :
      Filter.EventuallyEq (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)))
        (fun t : ℝ =>
          openQuadrantExtension
            ((((1 - t) • x0E + t • yE : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ)))
        (fun t : ℝ =>
          ((((x 1 ^ 2 / (2 * (1 - t)) - 2 * Real.sqrt (x 1) : ℝ))) : EReal)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases
        segment_basepoint_coords x t with
      ⟨_hFixed, _hAxis, hVertical⟩
    have hpos : 0 < 1 - t ∧ 0 < x 1 := ⟨sub_pos.mpr ht, hx.2⟩
    have hVerticalMem : ![1 - t, x 1] ∈ quadrant := by
      simpa [quadrant] using hpos
    -- On the vertical-axis segment the second coordinate stays fixed and positive.
    rw [hVertical]
    simp [openQuadrantExtension, hVerticalMem, interiorValue, hx.1, ht, hpos.1, hx.2]
  -- The reciprocal quadratic-over-linear term diverges to `+∞` along this segment.
  exact tendsto_nhds_unique (hlim.congr' hEventuallyEq) hverticalLim

private lemma closure_eq_primal :
    convexFunctionClosure openQuadrantExtension =
      primal := by
  funext x
  by_cases hxOpen : x ∈ quadrant
  · have hproperExt := openQuadrantExtension_proper
    have hxri :=
      basepoint_mem_relativeInterior hxOpen
    have hagree :=
      (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri
        (f := openQuadrantExtension) hproperExt).2
        ((EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).symm x) hxri
    have hExtVal :
        openQuadrantExtension x =
          primal x := by
      rcases hxOpen with ⟨hx0, hx1⟩
      have hxMem : x ∈ quadrant := ⟨hx0, hx1⟩
      simp [openQuadrantExtension, primal, hxMem, hx0, hx1.le]
    simpa using hagree.trans hExtVal
  · by_cases hneg : x 0 < 0 ∨ x 1 < 0
    · rw [closure_eq_top_outside_quadrant hneg]
      have hxNeZero : x ≠ 0 := by
        intro hxZero
        rcases hneg with hx0 | hx1
        · have : (0 : ℝ) < 0 := by simpa [hxZero] using hx0
          linarith
        · have : (0 : ℝ) < 0 := by simpa [hxZero] using hx1
          linarith
      have hnotBranch : ¬ (0 < x 0 ∧ 0 ≤ x 1) := by
        intro hbranch
        rcases hneg with hx0 | hx1
        · linarith
        · linarith
      -- A negative coordinate places the primal in the exterior `+∞` branch.
      simp [primal, hnotBranch, hxNeZero]
    · by_cases hvert : x 0 = 0 ∧ 0 < x 1
      · rw [closure_eq_top_on_verticalAxis hvert]
        have hxNeZero : x ≠ 0 := by
          intro hxZero
          have : x 1 = 0 := by simpa [hxZero]
          linarith
        have hnotBranch : ¬ (0 < x 0 ∧ 0 ≤ x 1) := by
          intro hbranch
          linarith [hbranch.1]
        -- The positive vertical axis also lands in the `+∞` branch of the primal.
        simp [primal, hnotBranch, hxNeZero]
      · have hx0nonneg : 0 ≤ x 0 := by
          by_contra hx0neg
          exact hneg (Or.inl (lt_of_not_ge hx0neg))
        have hx1nonneg : 0 ≤ x 1 := by
          by_contra hx1neg
          exact hneg (Or.inr (lt_of_not_ge hx1neg))
        have hx1zero : x 1 = 0 := by
          by_contra hx1zero
          have hx1pos : 0 < x 1 := lt_of_le_of_ne hx1nonneg (by simpa [eq_comm] using hx1zero)
          by_cases hx0zero : x 0 = 0
          · exact hvert ⟨hx0zero, hx1pos⟩
          · have hx0pos : 0 < x 0 := lt_of_le_of_ne hx0nonneg (Ne.symm hx0zero)
            exact hxOpen ⟨hx0pos, hx1pos⟩
        have hxAxis : x ∈ nonnegativeAxis := ⟨hx0nonneg, hx1zero⟩
        -- The remaining case is exactly the nonnegative `ξ₁`-axis, where both functions vanish.
        rw [closure_eq_zero_on_axis hxAxis, primal_on_axis hxAxis]

/-- The square-root-perturbed quadratic perspective is proper Jensen convex and lower
semicontinuous, and its effective domain has the open positive quadrant as interior. -/
theorem primal_closedProper_and_interior :
    IsJensenProperConvex primal ∧ LowerSemicontinuous primal ∧
      interior (effectiveDomain Set.univ primal) = ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) := by
  have hc := (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri
    openQuadrantExtension_proper).1
  rw [closure_eq_primal] at hc
  refine ⟨⟨⟨fun x => hc.2.2.2 x (mem_univ x), ⟨0, by simp [primal]⟩⟩, ?_⟩,
    hc.1.2, primal_domain ▸ interior_rightUpperRegion_union_origin⟩
  intro x y a b ha hb hab
  obtain rfl | ha := ha.eq_or_lt
  · have : b = 1 := by linarith
    simp [this]
  obtain rfl | hb := hb.eq_or_lt
  · have : a = 1 := by linarith
    simp [this]
  have h : 1 - b = a := by linarith
  simpa only [h] using
    (convexFunctionOn_iff_segment_inequality convex_univ hc.2.2.2).mp hc.2.1
      x (mem_univ x) y (mem_univ y) b hb (by linarith)

private lemma core_differentiableAt
    {x : Fin 2 → ℝ} (hx : x ∈ quadrant) :
    DifferentiableAt ℝ interiorValue x := by
  rcases hx with ⟨hx0, hx1⟩
  have hnum : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => y 1 ^ 2) x := by
    -- The numerator is a polynomial in the second coordinate.
    fun_prop
  have hden : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => 2 * y 0) x := by
    -- The denominator is a nonvanishing scalar multiple of the first coordinate.
    exact ((differentiable_apply 0).differentiableAt).const_mul 2
  have hinv : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => (2 * y 0)⁻¹) x := by
    refine hden.inv ?_
    positivity
  have hquot : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => y 1 ^ 2 / (2 * y 0)) x := by
    -- Rewrite division as multiplication by the reciprocal of the positive denominator.
    simpa only [Pi.mul_def, div_eq_mul_inv] using hnum.mul hinv
  have hsqrt : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => Real.sqrt (y 1)) x := by
    -- Positivity of `x 1` lets us apply the chain rule through `sqrt`.
    refine DifferentiableAt.sqrt (f := fun y : Fin 2 → ℝ => y 1) ?_ ?_
    · fun_prop
    · linarith
  -- Subtracting the `2 √ξ₂` term preserves differentiability on the open quadrant.
  exact hquot.sub
    (show DifferentiableAt ℝ (fun y : Fin 2 → ℝ => 2 * Real.sqrt (y 1)) x by
      simpa using hsqrt.const_mul 2)

/-- On the open positive quadrant, the coordinate gradient of the real branch is the explicit map
`gradient`. -/
lemma euclideanGradientAt_core
    {x : Fin 2 → ℝ} (hx : x ∈ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1})) :
    euclideanGradientAt interiorValue x =
      gradient x := by
  rcases hx with ⟨hx0, hx1⟩
  have hx : x ∈ quadrant := ⟨hx0, hx1⟩
  have hdiff : DifferentiableAt ℝ interiorValue x := by
    -- The previously established differentiability of the real interiorValue applies verbatim here.
    exact core_differentiableAt hx
  ext i
  fin_cases i
  · -- Along the first basis direction only the denominator changes, so the quotient rule gives
    -- the negative `ξ₂² / (2 ξ₁²)` coordinate.
    change
      (fderiv ℝ interiorValue x)
          (Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)) =
        -((x 1) ^ 2 / (2 * (x 0) ^ 2))
    have hline_from_fderiv :
        HasDerivAt
          (fun t : ℝ =>
            interiorValue
              (x + t • Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
          ((fderiv ℝ interiorValue x)
            (Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ))) 0 := by
      simpa [HasLineDerivAt, interiorValue] using
        (hdiff.hasFDerivAt.hasLineDerivAt
          (Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
    have hline_explicit :
        HasDerivAt
          (fun t : ℝ =>
            interiorValue
              (x + t • Pi.single (i := (0 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
          (-(x 1 ^ 2 / (2 * x 0 ^ 2))) 0 := by
      have hnum : HasDerivAt (fun _t : ℝ => x 1 ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (x := 0) (c := x 1 ^ 2))
      have hden_base : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
        simpa using (hasDerivAt_id 0).const_add (x 0)
      have hden : HasDerivAt (fun t : ℝ => 2 * (x 0 + t)) 2 0 := by
        simpa [mul_add, add_comm, add_left_comm, add_assoc] using hden_base.const_mul (2 : ℝ)
      have hquot :
          HasDerivAt (fun t : ℝ => x 1 ^ 2 / (2 * (x 0 + t)))
            ((0 * (2 * (x 0 + 0)) - x 1 ^ 2 * 2) / (2 * (x 0 + 0)) ^ 2) 0 := by
        simpa [Pi.div_def] using hnum.div hden (by positivity)
      have hquot' :
          HasDerivAt (fun t : ℝ => x 1 ^ 2 / (2 * (x 0 + t)))
            (-(x 1 ^ 2 / (2 * x 0 ^ 2))) 0 := by
        convert hquot using 1
        field_simp [hx0.ne']
        ring
      have hsqrtConst : HasDerivAt (fun _t : ℝ => 2 * Real.sqrt (x 1)) 0 0 := by
        simpa using (hasDerivAt_const (x := 0) (c := 2 * Real.sqrt (x 1)))
      simpa [interiorValue, Pi.add_apply, Pi.smul_apply] using hquot'
    exact hline_from_fderiv.unique hline_explicit
  · -- Along the second basis direction both the quadratic-over-linear term and the square-root
    -- term vary, and their derivatives combine to `ξ₂ / ξ₁ - ξ₂^{-1/2}`.
    change
      (fderiv ℝ interiorValue x)
          (Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)) =
        x 1 / x 0 - 1 / Real.sqrt (x 1)
    have hline_from_fderiv :
        HasDerivAt
          (fun t : ℝ =>
            interiorValue
              (x + t • Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
          ((fderiv ℝ interiorValue x)
            (Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ))) 0 := by
      simpa [HasLineDerivAt, interiorValue] using
        (hdiff.hasFDerivAt.hasLineDerivAt
          (Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
    have hline_explicit :
        HasDerivAt
          (fun t : ℝ =>
            interiorValue
              (x + t • Pi.single (i := (1 : Fin 2)) (M := fun _ : Fin 2 => ℝ) (1 : ℝ)))
          (x 1 / x 0 - 1 / Real.sqrt (x 1)) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
        simpa using (hasDerivAt_id 0).const_add (x 1)
      have hpow : HasDerivAt (fun t : ℝ => (x 1 + t) ^ 2) (2 * x 1) 0 := by
        simpa [two_mul, Pi.pow_def] using hbase.pow 2
      have hquot : HasDerivAt (fun t : ℝ => (x 1 + t) ^ 2 / (2 * x 0))
          ((2 * x 1) / (2 * x 0)) 0 := by
        exact hpow.div_const (2 * x 0)
      have hquot' : HasDerivAt (fun t : ℝ => (x 1 + t) ^ 2 / (2 * x 0))
          (x 1 / x 0) 0 := by
        convert hquot using 1
        field_simp [hx0.ne']
      have hx1_add_ne : x 1 + 0 ≠ 0 := by
        simpa using hx1.ne'
      have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (x 1 + t))
          (1 / (2 * Real.sqrt (x 1))) 0 := by
        simpa using hbase.sqrt hx1_add_ne
      have hsqrt' : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (x 1 + t))
          (1 / Real.sqrt (x 1)) 0 := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsqrt.const_mul (2 : ℝ)
      simpa [interiorValue, Pi.add_apply, Pi.smul_apply, Pi.sub_def] using
        hquot'.sub hsqrt'
    exact hline_from_fderiv.unique hline_explicit

/-- On the open positive quadrant, the extended-real primal has exactly the supporting
covector represented by its explicit gradient. -/
theorem subgradient_eq_singleton {x : Fin 2 → ℝ}
    (hx : x ∈ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1})) :
    subgradientInequalitySet primal x = {dotProductEquiv ℝ (Fin 2) (gradient x)} := by
  obtain ⟨hp, _, hi⟩ := primal_closedProper_and_interior
  have hnear : (fun y => (primal y).toReal) =ᶠ[nhds x] interiorValue := by
    filter_upwards [quadrant_open.mem_nhds hx] with y hy
    rw [primal_on_quadrant hy, EReal.toReal_coe]
  have hd := (core_differentiableAt hx).hasFDerivAt.congr_of_eventuallyEq hnear
  have hderiv (d : Fin 2 → ℝ) :
      (fderiv ℝ interiorValue x) d = dotProductEquiv ℝ (Fin 2) (gradient x) d := by
    rw [fderiv_apply_eq_dot_euclideanGradientAt, euclideanGradientAt_core hx]
    simp [dotProductEquiv_apply_apply]
  have hxFinite : x ∈ interior (finite_domain primal) := by
    rw [finite_domain_eq_effective_domain hp.1.1, ← effectiveDomain_univ_eq_effective_domain, hi]
    exact hx
  apply eq_singleton_iff_unique_mem.mpr
  constructor
  · intro y
    change primal x + (dotProductEquiv ℝ (Fin 2) (gradient x) (y - x) : EReal) ≤ primal y
    by_cases hy : y ∈ effective_domain primal
    · have hconv := (convexFunctionOn_univ_iff_is_convex_function primal).mp
        (properConvexFunctionOn_univ_of_jensen primal hp).1
      have hline := (hd.hasLineDerivAt (y - x)).hasDerivWithinAt (s := Set.Ioi 0)
      have hdir := hasDirectionalDerivativeAtOfHasDerivWithinAtIoi primal x (y - x) hxFinite hline
      have hsupport :=
        value_ge_value_add_directional_derivative_at_interior_finite_domain primal x y hconv hxFinite hy
      rwa [directional_derivative_eq_of_has_directional_derivative_at hdir, hderiv] at hsupport
    · have hyTop : primal y = ⊤ := top_unique (not_lt.mp (show ¬ primal y < ⊤ from hy))
      rw [hyTop]
      exact le_top
  · intro g hg
    let gCL : (Fin 2 → ℝ) →L[ℝ] ℝ := ⟨g, g.continuous_of_finiteDimensional⟩
    have hmin : IsLocalMin (fun y => (primal y).toReal - gCL (y - x)) x := by
      apply Filter.Eventually.mono (quadrant_open.mem_nhds hx)
      intro y hy
      have hs := hg y
      rw [primal_on_quadrant hx, primal_on_quadrant hy, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hs
      simpa [primal_on_quadrant hx, primal_on_quadrant hy, gCL, le_sub_iff_add_le] using hs
    have hz := hmin.hasFDerivAt_eq_zero (hd.sub
      (gCL.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)))
    apply LinearMap.ext
    intro d
    rw [← hderiv]
    exact (sub_eq_zero.mp (show (fderiv ℝ interiorValue x) d - g d = 0 by
      simpa [gCL] using DFunLike.congr_fun hz d)).symm

/-- The explicit gradient represents a supporting covector of the closed primal at every
point of the open positive quadrant. -/
theorem gradient_mem_subgradient {x : Fin 2 → ℝ}
    (hx : x ∈ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1})) :
    dotProductEquiv ℝ (Fin 2) (gradient x) ∈ subgradientInequalitySet primal x := by
  rw [subgradient_eq_singleton hx]
  exact mem_singleton _

end ReasLib.QuadraticOverLinearMinusSqrt
