/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.QuadraticOverLinear.MinusSqrt
public import ReasLib.Analysis.Convex.Legendre.Duality
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Legendre duality for a quadratic perspective minus a square root

On the positive quadrant the primal function is
`(x, y) ↦ y² / (2x) - 2√y`. It is of Legendre type there, and it has no
algebraic subgradient outside that quadrant, including on the finite
horizontal boundary ray. Its gradient maps the quadrant onto
`{(u, v) | u < 0 ∧ v < √(-2u)}`, with an explicit inverse.

On this open dual domain the Fenchel conjugate has value
`1 / (√(-2u) - v)`. Its extension by positive infinity is of Legendre
type there, and the two gradient maps give an involutive Legendre
transformation.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 26.
-/

@[expose] public section

namespace ReasLib.QuadraticOverLinearMinusSqrt

open ERealConvex Set
open scoped Topology

/-- The open positive quadrant of the primal coordinates. -/
abbrev primalQuadrant : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
/-- The nonnegative horizontal boundary ray of the primal domain. -/
abbrev nonnegativeAxis : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 1 = 0}

/-- The dual domain consists of points with first coordinate negative and second
coordinate below the square root of minus twice the first. -/
def dualDomain : Set (Fin 2 → ℝ) :=
  {xStar | xStar 0 < 0 ∧ xStar 1 < Real.sqrt (-2 * xStar 0)}

/-- The explicit inverse of the gradient map on the dual domain `C*`, obtained by writing
`s = (-2 ξ₁*)^{1/2}`, solving `ξ₂ / ξ₁ = s` and `ξ₂* = s - ξ₂^{-1/2}`, and hence
`ξ₂ = 1 / (s - ξ₂*)^2` and `ξ₁ = 1 / (s * (s - ξ₂*)^2)`. -/
noncomputable def inverseGradient : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun xStar =>
    let s := Real.sqrt (-2 * xStar 0)
    ![
      1 / (s * (s - xStar 1) ^ 2),
      1 / ((s - xStar 1) ^ 2)
    ]

/-- The explicit Fenchel conjugate formula on the dual domain of the
quadratic-over-linear-minus-square-root example, extended by `+∞` outside that domain. -/
noncomputable def dual : (Fin 2 → ℝ) → EReal := by
  classical
  exact fun xStar =>
    if xStar ∈ dualDomain then
      ((1 / (Real.sqrt (-2 * xStar 0) - xStar 1) : ℝ) : EReal)
    else
      ⊤

/-- On the dual domain the inverse gradient lands in the open positive quadrant, and
applying the gradient there recovers the dual point. -/
lemma inverseGradient_mem_and_right_inv
    {xStar : Fin 2 → ℝ} (hxStar : xStar ∈ dualDomain) :
    inverseGradient xStar ∈ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) ∧
      gradient
          (inverseGradient xStar) = xStar := by
  rcases hxStar with ⟨hx0neg, hx1lt⟩
  set s : ℝ := Real.sqrt (-2 * xStar 0)
  set d : ℝ := s - xStar 1
  have hs_pos : 0 < s := by
    apply Real.sqrt_pos.2
    nlinarith
  have hd_pos : 0 < d := by
    dsimp [d]
    linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hs_sq : s ^ 2 = -2 * xStar 0 := by
    dsimp [s]
    simpa [pow_two] using Real.sq_sqrt (show 0 ≤ -2 * xStar 0 by nlinarith)
  have hsqrt_inv_sq : Real.sqrt (1 / d ^ 2) = 1 / d := by
    have hrewrite : 1 / d ^ 2 = (1 / d) ^ 2 := by
      field_simp [hd_ne]
    rw [hrewrite, Real.sqrt_sq_eq_abs, abs_of_nonneg]
    positivity
  constructor
  · -- Both coordinates of the inverse point are positive because `s > 0` and `d > 0`.
    constructor <;> dsimp [inverseGradient, s, d] <;> positivity
  · -- The inverse formulas solve the two gradient equations exactly.
    ext i
    fin_cases i
    · change -((1 / d ^ 2) ^ 2 / (2 * (1 / (s * d ^ 2)) ^ 2)) = xStar 0
      have hcalc : -((1 / d ^ 2) ^ 2 / (2 * (1 / (s * d ^ 2)) ^ 2)) = -(s ^ 2 / 2) := by
        field_simp [hs_ne, hd_ne]
      rw [hcalc, hs_sq]
      ring
    · change 1 / d ^ 2 / (1 / (s * d ^ 2)) - 1 / Real.sqrt (1 / d ^ 2) = xStar 1
      rw [hsqrt_inv_sq]
      have hcalc : 1 / d ^ 2 / (1 / (s * d ^ 2)) - 1 / (1 / d) = s - d := by
        field_simp [hs_ne, hd_ne]
      rw [hcalc]
      dsimp [d]
      ring

/-- Any Euclidean supporting-slope selection on the open positive quadrant agrees
with the explicit gradient. -/
private lemma selector_eq_gradient
    {grad : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hgrad :
      ∀ x ∈ primalQuadrant,
        dotProductEquiv ℝ (Fin 2) (grad x) ∈
          subgradientInequalitySet primal x) :
    ∀ x ∈ primalQuadrant, grad x = gradient x := by
  intro x hx
  have hmem :
      dotProductEquiv ℝ (Fin 2) (grad x) ∈
        subgradientInequalitySet primal x :=
    hgrad x hx
  have hsingleton :=
    subgradient_eq_singleton hx
  rw [hsingleton] at hmem
  exact
    (dotProductEquiv ℝ (Fin 2)).injective
      (by simpa using Set.mem_singleton_iff.1 hmem)

/-- The explicit gradient maps the open positive quadrant into the dual domain. -/
lemma gradient_mem_dualDomain
    {x : Fin 2 → ℝ} (hx : x ∈ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1})) :
    gradient x ∈ dualDomain := by
  rcases hx with ⟨hx0, hx1⟩
  constructor
  · -- The first coordinate is `- ξ₂² / (2 ξ₁²)`, hence strictly negative on the open quadrant.
    have hpos : 0 < x 1 ^ 2 / (2 * x 0 ^ 2) := by positivity
    dsimp [gradient]
    linarith
  · have hratio_pos : 0 < x 1 / x 0 := by positivity
    have hsqrt :
        Real.sqrt (-2 * (gradient x) 0) = x 1 / x 0 := by
      have hcalc : -2 * (gradient x) 0 = (x 1 / x 0) ^ 2 := by
        calc
          -2 * (gradient x) 0
              = -2 * (-((x 1) ^ 2 / (2 * (x 0) ^ 2))) := by
                  simp [gradient]
          _ = (x 1 / x 0) ^ 2 := by
                field_simp [hx0.ne']
      rw [hcalc, Real.sqrt_sq_eq_abs, abs_of_nonneg hratio_pos.le]
    -- The second coordinate is exactly `ξ₂ / ξ₁` minus a positive correction term.
    rw [hsqrt]
    dsimp [gradient]
    exact sub_lt_self _ (by positivity)

/-- The pairing at the inverse-gradient point minus the primal value is the reciprocal
of `√(-2 ξ₁*) - ξ₂*` on the dual domain. -/
private lemma pairing_sub_primal_inverseGradient
    {xStar : Fin 2 → ℝ} (hxStar : xStar ∈ dualDomain) :
    (((dotProduct
        (inverseGradient xStar) xStar : ℝ) : EReal) -
      primal
        (inverseGradient xStar)) =
      ((1 / (Real.sqrt (-2 * xStar 0) - xStar 1) : ℝ) : EReal) := by
  rcases hxStar with ⟨hx0neg, hx1lt⟩
  set s : ℝ := Real.sqrt (-2 * xStar 0)
  set d : ℝ := s - xStar 1
  have hs_pos : 0 < s := by
    apply Real.sqrt_pos.2
    nlinarith
  have hd_pos : 0 < d := by
    dsimp [d]
    linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hx0_eq : xStar 0 = -(s ^ 2) / 2 := by
    have hs_sq : s ^ 2 = -2 * xStar 0 := by
      dsimp [s]
      simpa [pow_two] using Real.sq_sqrt (show 0 ≤ -2 * xStar 0 by nlinarith)
    nlinarith
  have hx1_eq : xStar 1 = s - d := by
    dsimp [d]
    ring
  have hsqrt_inv_sq : Real.sqrt (1 / d ^ 2) = 1 / d := by
    have hrewrite : 1 / d ^ 2 = (1 / d) ^ 2 := by
      field_simp [hd_ne]
    rw [hrewrite, Real.sqrt_sq_eq_abs, abs_of_nonneg]
    positivity
  have hpair :
      (dotProduct
        (inverseGradient xStar) xStar : ℝ) =
        s / (2 * d ^ 2) - 1 / d := by
    -- Expanding the pairing and rewriting the dual coordinates leaves a rational identity in
    -- the auxiliary variables `s = √(-2 ξ₁*)` and `d = s - ξ₂*`.
    simp [inverseGradient, dotProduct,
      Fin.sum_univ_two, s, d]
    rw [hx0_eq, hx1_eq]
    field_simp [hs_ne, hd_ne]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hs_pos.le]
    ring
  have hmem :
      inverseGradient xStar ∈ primalQuadrant :=
    (inverseGradient_mem_and_right_inv
      (xStar := xStar) ⟨hx0neg, hx1lt⟩).1
  have hfun :
      primal
          (inverseGradient xStar) =
        (((s / (2 * d ^ 2) - 2 / d : ℝ)) : EReal) := by
    -- On the inverse point we are back in the real branch of the primal function.
    rw [primal, ite_eq_left ⟨hmem.1, hmem.2.le⟩]
    unfold interiorValue
    have hvalueReal :
        ((inverseGradient xStar) 1 ^ 2 /
            (2 * (inverseGradient xStar) 0) -
          2 * Real.sqrt ((inverseGradient xStar) 1) : ℝ) =
          s / (2 * d ^ 2) - 2 / d := by
      change ((1 / d ^ 2) ^ 2 / (2 * (1 / (s * d ^ 2))) - 2 * Real.sqrt (1 / d ^ 2) : ℝ) =
          s / (2 * d ^ 2) - 2 / d
      rw [hsqrt_inv_sq]
      field_simp [hs_ne, hd_ne]
    exact congrArg (fun r : ℝ => (r : EReal)) hvalueReal
  -- The Fenchel-Young subtraction collapses to a single reciprocal after one final field
  -- calculation in `d = √(-2 ξ₁*) - ξ₂*`.
  rw [hpair, hfun, EReal.coe_sub]
  have hreal :
      s / (2 * d ^ 2) - 1 / d - (s / (2 * d ^ 2) - 2 / d) = 1 / d := by
    field_simp [hd_ne]
    ring
  exact congrArg (fun r : ℝ => (r : EReal)) hreal

private theorem primal_on_quadrant {x : Fin 2 → ℝ} (hx : x ∈ primalQuadrant) :
    primal x = (interiorValue x : EReal) := by
  simp [primal, hx.1, hx.2.le]

private lemma primal_on_axis
    {x : Fin 2 → ℝ} (hx : x ∈ nonnegativeAxis) :
    primal x = (0 : EReal) := by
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

private lemma axisPerturbation_mem_quadrant
    {x : Fin 2 → ℝ} (hx : x ∈ nonnegativeAxis) {t : ℝ} (ht : 0 < t) :
    x + ![t ^ 3, t ^ 2] ∈ primalQuadrant := by
  rcases hx with ⟨hx0, hx1⟩
  constructor
  · -- The first coordinate picks up the strictly positive `t^3` term.
    have ht3 : 0 < t ^ 3 := by positivity
    simpa using add_pos_of_nonneg_of_pos hx0 ht3
  · have ht2 : 0 < t ^ 2 := by positivity
    -- The second coordinate becomes exactly `t^2`, so it is strictly positive.
    simp [hx1, ht2]

/-- Along the positive perturbation `x + (t³, t²)` of a point on the nonnegative horizontal
axis, the primal equals `t⁴ / (2 (x₀ + t³)) - 2t`. -/
private lemma axisPerturbation_value
    {x : Fin 2 → ℝ} (hx : x ∈ nonnegativeAxis) {t : ℝ} (ht : 0 < t) :
    primal (x + ![t ^ 3, t ^ 2]) =
      (((t ^ 4 / (2 * (x 0 + t ^ 3)) - 2 * t : ℝ)) : EReal) := by
  rcases hx with ⟨hx0, hx1⟩
  have hmem :
      x + ![t ^ 3, t ^ 2] ∈ primalQuadrant :=
    axisPerturbation_mem_quadrant ⟨hx0, hx1⟩ ht
  have ht_nonneg : 0 ≤ t := le_of_lt ht
  -- Rewrite through the interior branch, then simplify the perturbed coordinates explicitly.
  rw [primal_on_quadrant hmem]
  unfold interiorValue
  have hreal :
      ((x + ![t ^ 3, t ^ 2]) 1 ^ 2 / (2 * (x + ![t ^ 3, t ^ 2]) 0) -
        2 * Real.sqrt ((x + ![t ^ 3, t ^ 2]) 1) : ℝ) =
      (t ^ 4 / (2 * (x 0 + t ^ 3)) - 2 * t : ℝ) := by
    calc
      (x + ![t ^ 3, t ^ 2]) 1 ^ 2 / (2 * (x + ![t ^ 3, t ^ 2]) 0) -
          2 * Real.sqrt ((x + ![t ^ 3, t ^ 2]) 1) =
        (t ^ 2) ^ 2 / (2 * (x 0 + t ^ 3)) - 2 * Real.sqrt (t ^ 2) := by
          simp [hx1]
      _ = (t ^ 2) ^ 2 / (2 * (x 0 + t ^ 3)) - 2 * t := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg]
      _ = t ^ 4 / (2 * (x 0 + t ^ 3)) - 2 * t := by
          ring_nf
  exact congrArg (fun r : ℝ => (r : EReal)) hreal

/-- The primal function has no algebraic subgradient on its nonnegative horizontal axis. -/
lemma axis_subgradient_empty
    {x : Fin 2 → ℝ} (hx : x ∈ nonnegativeAxis) :
    subgradientInequalitySet primal x = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  intro g hg
  let a : ℝ := g ![1, 0]
  let b : ℝ := g ![0, 1]
  let M : ℝ := |a| + |b| + 1
  let t : ℝ := min 1 (1 / (4 * M))
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have ht_pos : 0 < t := by
    dsimp [t]
    apply lt_min
    · norm_num
    · positivity
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    exact min_le_left _ _
  have ht_le_bound : t ≤ 1 / (4 * M) := by
    dsimp [t]
    exact min_le_right _ _
  have hxValue :
      primal x = (0 : EReal) :=
    primal_on_axis hx
  have hineq :=
    hg (x + ![t ^ 3, t ^ 2])
  have hperturbValue :
      primal (x + ![t ^ 3, t ^ 2]) =
        (((t ^ 4 / (2 * (x 0 + t ^ 3)) - 2 * t : ℝ)) : EReal) :=
    axisPerturbation_value hx ht_pos
  have hsub :
      (x + ![t ^ 3, t ^ 2]) - x = (![t ^ 3, t ^ 2] : Fin 2 → ℝ) := by
    ext i
    fin_cases i
    · change Matrix.vecHead x + t ^ 3 - x 0 = t ^ 3
      have hx0' : Matrix.vecHead x = x 0 := rfl
      simp [hx0']
    · change Matrix.vecHead (Matrix.vecTail x) + t ^ 2 - x 1 = t ^ 2
      have hx1' : Matrix.vecHead (Matrix.vecTail x) = x 1 := rfl
      simp [hx1']
  have hineqReal :
      g (![t ^ 3, t ^ 2] : Fin 2 → ℝ) ≤ t ^ 4 / (2 * (x 0 + t ^ 3)) - 2 * t := by
    have hineqE :
        (((g (![t ^ 3, t ^ 2] : Fin 2 → ℝ) : ℝ)) : EReal) ≤
          primal (x + ![t ^ 3, t ^ 2]) := by
      have hineq' := hineq
      simpa [hxValue, hsub, add_comm, add_left_comm, add_assoc] using hineq'
    rw [hperturbValue] at hineqE
    exact_mod_cast hineqE
  have hvec :
      (![t ^ 3, t ^ 2] : Fin 2 → ℝ) = t ^ 3 • ![1, 0] + t ^ 2 • ![0, 1] := by
    ext i
    fin_cases i <;> simp [pow_succ, mul_comm, mul_left_comm, mul_assoc]
  have hgVec :
      g (![t ^ 3, t ^ 2] : Fin 2 → ℝ) = a * t ^ 3 + b * t ^ 2 := by
    -- Expanding in the standard basis turns the affine support term into a polynomial in `t`.
    rw [hvec, map_add, map_smul, map_smul]
    dsimp [a, b]
    ring
  have ht_sq_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
  have ht3_le_t2 : t ^ 3 ≤ t ^ 2 := by
    nlinarith [ht_pos, ht_le_one]
  have hsum_le_Mt2 :
      |a| * t ^ 3 + |b| * t ^ 2 ≤ M * t ^ 2 := by
    dsimp [M]
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hMt_le_quarter : M * t ≤ (1 / 4 : ℝ) := by
    have h :
        4 * M * t ≤ 4 * M * (1 / (4 * M)) := by
      exact mul_le_mul_of_nonneg_left ht_le_bound (by positivity)
    have hEq : 4 * M * (1 / (4 * M)) = 1 := by
      field_simp [hMpos.ne']
    nlinarith [h]
  have hMt2_le_tquarter : M * t ^ 2 ≤ t / 4 := by
    calc
      M * t ^ 2 = (M * t) * t := by ring
      _ ≤ (1 / 4 : ℝ) * t := by
        exact mul_le_mul_of_nonneg_right hMt_le_quarter ht_pos.le
      _ = t / 4 := by ring
  have ht3_nonneg : 0 ≤ t ^ 3 := by positivity
  have habs_sum :
      |a * t ^ 3 + b * t ^ 2| ≤ |a| * t ^ 3 + |b| * t ^ 2 := by
    have htri : |a * t ^ 3 + b * t ^ 2| ≤ |a * t ^ 3| + |b * t ^ 2| :=
      abs_add_le _ _
    calc
      |a * t ^ 3 + b * t ^ 2| ≤ |a * t ^ 3| + |b * t ^ 2| := htri
      _ = |a| * t ^ 3 + |b| * t ^ 2 := by
        rw [abs_mul, abs_mul]
        simp [abs_of_nonneg, ht_sq_nonneg, ht3_nonneg]
  have habsPoly :
      |a * t ^ 3 + b * t ^ 2| ≤ t / 4 := by
    calc
      |a * t ^ 3 + b * t ^ 2| ≤ |a| * t ^ 3 + |b| * t ^ 2 := habs_sum
      _ ≤ M * t ^ 2 := hsum_le_Mt2
      _ ≤ t / 4 := hMt2_le_tquarter
  have hpolyLower :
      -(t / 4) ≤ a * t ^ 3 + b * t ^ 2 := by
    calc
      -(t / 4) ≤ -|a * t ^ 3 + b * t ^ 2| := by
        nlinarith [habsPoly]
      _ ≤ a * t ^ 3 + b * t ^ 2 := neg_abs_le _
  have hfrac_le : t ^ 4 / (2 * (x 0 + t ^ 3)) ≤ t / 2 := by
    rcases hx with ⟨hx0, _hx1⟩
    have hnum_le : t ^ 4 ≤ t * (x 0 + t ^ 3) := by
      nlinarith [hx0, ht_pos.le]
    have hden_pos : 0 < 2 * (x 0 + t ^ 3) := by
      have ht3_pos : 0 < t ^ 3 := by positivity
      positivity
    refine (div_le_iff₀ hden_pos).2 ?_
    nlinarith [hnum_le]
  have hleftUpper :
      t ^ 4 / (2 * (x 0 + t ^ 3)) - 2 * t ≤ -(3 / 2 : ℝ) * t := by
    nlinarith [hfrac_le]
  have hcontradiction :
      -(t / 4) ≤ -(3 / 2 : ℝ) * t := by
    rw [hgVec] at hineqReal
    exact le_trans hpolyLower (le_trans hineqReal hleftUpper)
  have : (5 / 4 : ℝ) * t ≤ 0 := by
    nlinarith [hcontradiction]
  linarith [ht_pos]

/-- A positive convex combination of points in the open positive quadrant stays in the quadrant. -/
lemma quadrant_combo_mem
    {x y : Fin 2 → ℝ} (hx : x ∈ primalQuadrant) (hy : y ∈ primalQuadrant)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ primalQuadrant := by
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  constructor
  · -- Both first coordinates stay strictly positive under a positive convex combination.
    have : 0 < a * x 0 + b * y 0 := by
      nlinarith
    simpa [smul_eq_mul] using this
  · -- The same positivity argument applies to the second coordinate.
    have : 0 < a * x 1 + b * y 1 := by
      nlinarith
    simpa [smul_eq_mul] using this

/-- The positive quadratic perspective satisfies the two-point convexity inequality. -/
theorem perspective_convex_combo
    {x y : Fin 2 → ℝ} (hx : x ∈ primalQuadrant) (hy : y ∈ primalQuadrant)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a • x + b • y) 1 ^ 2 / (2 * (a • x + b • y) 0) ≤
      a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0)) :=
  convexOn_quadraticOverLinear_pos.2 hx.1 hy.1 ha.le hb.le hab

/-- For fixed positive second coordinate, the quadratic perspective is strictly convex in the first. -/
lemma strictConvex_fixedSecond
    {u v c a b : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (huv : u ≠ v)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    c ^ 2 / (2 * (a * u + b * v)) <
      a * (c ^ 2 / (2 * u)) + b * (c ^ 2 / (2 * v)) := by
  have hdiff :
      a * (c ^ 2 / (2 * u)) + b * (c ^ 2 / (2 * v)) - c ^ 2 / (2 * (a * u + b * v)) =
        c ^ 2 * (a * b * (u - v) ^ 2) / (2 * u * v * (a * u + b * v)) := by
    have hsum_ne : 2 * (a * u + b * v) ≠ 0 := by
      positivity
    field_simp [hu.ne', hv.ne', hsum_ne]
    have hab' : b = 1 - a := by
      linarith
    rw [hab']
    ring_nf
  have hsq : 0 < (u - v) ^ 2 := by
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
  have hgt :
      0 <
        a * (c ^ 2 / (2 * u)) + b * (c ^ 2 / (2 * v)) -
          c ^ 2 / (2 * (a * u + b * v)) := by
    rw [hdiff]
    have hden : 0 < 2 * u * v * (a * u + b * v) := by
      positivity
    have hnum : 0 < c ^ 2 * (a * b * (u - v) ^ 2) := by
      have hc_sq : 0 < c ^ 2 := by positivity
      have hab_pos : 0 < a * b := mul_pos ha hb
      exact mul_pos hc_sq (mul_pos hab_pos hsq)
    exact div_pos hnum hden
  linarith

/-- The primal function is strictly convex on the open positive quadrant. -/
lemma primal_strictConvexOn :
    StrictConvexOn ℝ primalQuadrant
      (fun x => (primal x).toReal) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx1⟩
    rcases hy with ⟨hy0, hy1⟩
    constructor
    · -- Convexity only needs nonnegative weights, and positivity of the endpoints is preserved.
      have hxTerm : 0 ≤ a * x 0 := mul_nonneg ha hx0.le
      have hyTerm : 0 ≤ b * y 0 := mul_nonneg hb hy0.le
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        simpa [smul_eq_mul, ha0, hb1] using hy0
      · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hxTermPos : 0 < a * x 0 := mul_pos haPos hx0
        have : 0 < a * x 0 + b * y 0 := add_pos_of_pos_of_nonneg hxTermPos hyTerm
        simpa [smul_eq_mul] using this
    · have : 0 < a * x 1 + b * y 1 := by
        have hxTerm : 0 ≤ a * x 1 := mul_nonneg ha hx1.le
        have hyTerm : 0 ≤ b * y 1 := mul_nonneg hb hy1.le
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          simpa [smul_eq_mul, ha0, hb1] using hy1
        · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hxTermPos : 0 < a * x 1 := mul_pos haPos hx1
          exact add_pos_of_pos_of_nonneg hxTermPos hyTerm
      simpa [smul_eq_mul] using this
  · intro x hx y hy hxy a b ha hb hab
    let z : Fin 2 → ℝ := a • x + b • y
    have hz : z ∈ primalQuadrant :=
      quadrant_combo_mem hx hy ha hb hab
    have hxReal :
        (primal x).toReal =
          x 1 ^ 2 / (2 * x 0) - 2 * Real.sqrt (x 1) := by
      -- Inside the open quadrant the `EReal` value is represented by the explicit real formula.
      simpa only [interiorValue, EReal.toReal_coe] using congrArg EReal.toReal (primal_on_quadrant hx)
    have hyReal :
        (primal y).toReal =
          y 1 ^ 2 / (2 * y 0) - 2 * Real.sqrt (y 1) := by
      -- The same branch reduction applies at the second endpoint.
      simpa only [interiorValue, EReal.toReal_coe] using congrArg EReal.toReal (primal_on_quadrant hy)
    have hzReal :
        (primal z).toReal =
          z 1 ^ 2 / (2 * z 0) - 2 * Real.sqrt (z 1) := by
      -- The midpoint stays in the open quadrant, so we again use the real branch.
      simpa only [interiorValue, EReal.toReal_coe] using congrArg EReal.toReal (primal_on_quadrant hz)
    by_cases hsecond : x 1 = y 1
    · have hfirst : x 0 ≠ y 0 := by
        intro h0
        apply hxy
        ext i
        fin_cases i
        · simpa using h0
        · simpa [hsecond]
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
        simpa [z, hz1, hsecond, smul_eq_mul] using
          strictConvex_fixedSecond
            hx0 hy0 hx1 hfirst ha hb hab
      -- The shared `-2 √ξ₂` term cancels, leaving the strict first-coordinate inequality.
      change (primal z).toReal <
          a * (primal x).toReal +
            b * (primal y).toReal
      rw [hxReal, hyReal, hzReal]
      have hySqrt : Real.sqrt (y 1) = Real.sqrt (x 1) := by rw [hsecond]
      have hzSqrt :
          Real.sqrt (z 1) = Real.sqrt (x 1) := by
        rw [hz1]
      rw [hySqrt, hzSqrt]
      have hright :
          a * (x 1 ^ 2 / (2 * x 0) - 2 * Real.sqrt (x 1)) +
              b * (y 1 ^ 2 / (2 * y 0) - 2 * Real.sqrt (x 1)) =
            (a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0))) -
              2 * Real.sqrt (x 1) := by
        calc
          a * (x 1 ^ 2 / (2 * x 0) - 2 * Real.sqrt (x 1)) +
              b * (y 1 ^ 2 / (2 * y 0) - 2 * Real.sqrt (x 1)) =
            (a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0))) -
              (a + b) * (2 * Real.sqrt (x 1)) := by
                ring
          _ =
            (a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0))) -
              2 * Real.sqrt (x 1) := by
                rw [hab]
                ring
      rw [hright]
      exact sub_lt_sub_right hquad (2 * Real.sqrt (x 1))
    · have hsqrt :
          -2 * Real.sqrt (z 1) <
            a * (-2 * Real.sqrt (x 1)) + b * (-2 * Real.sqrt (y 1)) := by
        rcases hx with ⟨_hx0, hx1⟩
        rcases hy with ⟨_hy0, hy1⟩
        have hsqrtBase := Real.strictConcaveOn_sqrt.2 hx1.le hy1.le hsecond ha hb hab
        have hsqrtScaled :
            2 * (a * Real.sqrt (x 1) + b * Real.sqrt (y 1)) < 2 * Real.sqrt (z 1) := by
          simpa [z, smul_eq_mul] using
            mul_lt_mul_of_pos_left hsqrtBase (by norm_num : 0 < (2 : ℝ))
        have hsqrtNeg :
            -(2 * Real.sqrt (z 1)) < -(2 * (a * Real.sqrt (x 1) + b * Real.sqrt (y 1))) := by
          exact neg_lt_neg hsqrtScaled
        ring_nf at hsqrtNeg ⊢
        linarith
      have hquad :
          z 1 ^ 2 / (2 * z 0) ≤
            a * (x 1 ^ 2 / (2 * x 0)) + b * (y 1 ^ 2 / (2 * y 0)) :=
        perspective_convex_combo hx hy ha hb hab
      -- In the genuinely two-dimensional case, the strictness is supplied by the `-2 √ξ₂` term.
      change (primal z).toReal <
          a * (primal x).toReal +
            b * (primal y).toReal
      rw [hxReal, hyReal, hzReal]
      linarith

/-- The primal function has no algebraic subgradient outside the open positive quadrant. -/
theorem primal_subgradient_eq_empty {x : Fin 2 → ℝ} (hx : x ∉ primalQuadrant) :
    subgradientInequalitySet primal x = ∅ := by
  by_cases h : 0 < x 0 ∧ 0 ≤ x 1
  · exact axis_subgradient_empty ⟨h.1.le, le_antisymm (not_lt.mp (fun hpos => hx ⟨h.1, hpos⟩)) h.2⟩
  by_cases hz : x = 0
  · subst x
    exact axis_subgradient_empty (by simp [nonnegativeAxis])
  have htop : primal x = ⊤ := by simp [primal, h, hz]
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro g hg
  have hzero := hg (0 : Fin 2 → ℝ)
  rw [htop] at hzero
  have hbad : (⊤ : EReal) ≤ 0 := by simpa [primal] using hzero
  exact not_top_le_coe 0 hbad

/-- Every point with an algebraic subgradient lies in the open positive quadrant. -/
theorem subgradientDomain_subset_quadrant :
    {x | subgradientInequalitySet primal x ≠ ∅} ⊆ {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1} := by
  intro x hx
  by_contra h
  exact hx (primal_subgradient_eq_empty h)

/-- The quadratic perspective minus twice the square root is of Legendre type on
the open positive quadrant. Its gradient maps onto the interior of the Fenchel
conjugate's effective domain and is inverted there by `inverseGradient`. On that
domain the Fenchel conjugate is the reciprocal `1 / (√(-2 ξ₁*) - ξ₂*)`. Its
extension by `+∞` is of Legendre type and the explicit maps give an involutive
Legendre conjugacy. -/
theorem legendre_dual_data :
    IsLegendreTypeOn ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) primal ∧
      (∀ x ∈ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}),
        (gradient x) 0 =
            -((x 1) ^ 2 / (2 * (x 0) ^ 2)) ∧
          (gradient x) 1 =
            x 1 / x 0 - 1 / Real.sqrt (x 1)) ∧
      gradient '' ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) =
        dualDomain ∧
      dualDomain =
        interior
          (effectiveDomain (Set.univ : Set (Fin 2 → ℝ))
            (ERealConvex.fenchelConjugate primal)) ∧
      (∀ xStar ∈ dualDomain,
        let s := Real.sqrt (-2 * xStar 0)
        inverseGradient xStar ∈ ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) ∧
          gradient
              (inverseGradient xStar) = xStar ∧
          (inverseGradient xStar) 0 =
            1 / (s * (s - xStar 1) ^ 2) ∧
          (inverseGradient xStar) 1 =
            1 / ((s - xStar 1) ^ 2)) ∧
      Set.EqOn
        (ERealConvex.fenchelConjugate primal)
        dual
        dualDomain ∧
      (∀ xStar ∈ dualDomain,
        dual xStar =
          ((1 / (Real.sqrt (-2 * xStar 0) - xStar 1) : ℝ) : EReal)) ∧
      IsLegendreTypeOn dualDomain
        dual ∧
      ∃ L : InvolutiveLegendreTransformationOn (fun x y : Fin 2 → ℝ => dotProduct x y)
          ({x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}) primal,
        L.target = dualDomain ∧
          L.toFun = gradient ∧
          L.invFun = inverseGradient ∧
          Set.EqOn L.conjFun dual
            dualDomain := by
  classical
  obtain ⟨hp, hlsc, hi⟩ := primal_closedProper_and_interior
  have hproper := properConvexFunctionOn_univ_of_jensen primal hp
  have hclosed : ERealFunction.ClosedConvexFunction primal := ⟨hproper.1, hlsc⟩
  have hsmooth : IsEssentiallySmooth primal :=
    (subgradient_rightUnique_iff_essentiallySmooth primal hp hlsc).mp (by
      intro x g h hg hh
      by_cases hx : x ∈ primalQuadrant
      · rw [subgradient_eq_singleton hx] at hg hh
        exact (mem_singleton_iff.mp hg).trans (mem_singleton_iff.mp hh).symm
      · simp [primal_subgradient_eq_empty hx] at hg)
  have hLegInterior :
      IsLegendreTypeOn (interior (effectiveDomain Set.univ primal)) primal :=
    (legendreTypeOn_interior_iff primal hp).mpr
      ⟨hi.symm ▸ primal_strictConvexOn, hsmooth⟩
  have hLeg : IsLegendreTypeOn primalQuadrant primal := by
    rw [hi] at hLegInterior
    exact hLegInterior
  have hduality := legendreTypeOn_interior_iff_fenchelConjugate primal hp hlsc
  obtain ⟨L, htarget, _, _, _, _, grad, _gradStar, hLgrad, _, hgrad, _, _,
    hgradStarUnique, _⟩ := hduality.2 hLegInterior
  have hGradEq : EqOn grad gradient primalQuadrant :=
    selector_eq_gradient (fun x hx => hgrad x (hi.symm ▸ hx))
  have himage : gradient '' primalQuadrant = dualDomain := by
    refine subset_antisymm (image_subset_iff.mpr (fun _ => gradient_mem_dualDomain)) ?_
    intro y hy
    obtain ⟨hmem, hright⟩ := inverseGradient_mem_and_right_inv hy
    exact ⟨inverseGradient y, hmem, hright⟩
  have hDualInterior : dualDomain = interior (effectiveDomain Set.univ (fenchelConjugate primal)) := by
    calc
      dualDomain = gradient '' primalQuadrant := himage.symm
      _ = grad '' primalQuadrant := hGradEq.image_eq.symm
      _ = L.target := by rw [L.image_eq, hLgrad, hi]
      _ = _ := htarget
  have hswap := mem_subgradient_iff_mem_conjugate_subgradient primal hclosed hproper
  let forward := LegendreConjugatePackageOn.ofFenchelSubgradient
    (C := primalQuadrant) hproper gradient (fun _ => gradient_mem_subgradient)
  have hValue (y : Fin 2 → ℝ) (hy : y ∈ dualDomain) :
      dual y = ((1 / (Real.sqrt (-2 * y 0) - y 1) : ℝ) : EReal) := by
    simp [dual, hy]
  have hagree : EqOn (fenchelConjugate primal) dual dualDomain := by
    intro y hy
    obtain ⟨hmem, hright⟩ := inverseGradient_mem_and_right_inv hy
    have h := forward.value_eq hmem
    change fenchelConjugate primal (gradient (inverseGradient y)) =
      ((dotProduct (inverseGradient y) (gradient (inverseGradient y)) : ℝ) : EReal) -
        primal (inverseGradient y) at h
    rw [hright] at h
    exact h.trans ((pairing_sub_primal_inverseGradient hy).trans (hValue y hy).symm)
  refine ⟨hLeg, ?_, himage, hDualInterior, ?_, hagree, hValue, ?_, ?_⟩
  · intro x _
    simp [gradient]
  · intro y hy
    obtain ⟨hmem, hright⟩ := inverseGradient_mem_and_right_inv hy
    exact ⟨hmem, hright, rfl, rfl⟩
  · have hLegDual : IsLegendreTypeOn dualDomain (fenchelConjugate primal) :=
      hDualInterior.symm ▸ hduality.1.mp hLegInterior
    obtain ⟨hne, hopen, hconv, _, hstrict, _hproperDual, gradDual,
      hgradMem, _, hblowup⟩ := hLegDual
    have hdominated (y : Fin 2 → ℝ) : fenchelConjugate primal y ≤ dual y := by
      by_cases hy : y ∈ dualDomain
      · exact (hagree hy).le
      · simp [dual, hy]
    have hsupport (y : Fin 2 → ℝ) (hy : y ∈ dualDomain) :
        dotProductEquiv ℝ (Fin 2) (gradDual y) ∈ subgradientInequalitySet dual y := by
      intro z
      rw [← hagree hy]
      exact (hgradMem y hy z).trans (hdominated z)
    let branch : (Fin 2 → ℝ) → ℝ := fun y => 1 / (Real.sqrt (-2 * y 0) - y 1)
    have hstrictBranch : StrictConvexOn ℝ dualDomain branch :=
      hstrict.congr (fun y hy => by
        simp [hagree hy, hValue y hy, branch])
    have hproper' : ProperConvexFunctionOn dualDomain dual := by
      have heq : epigraph dualDomain dual = epigraph dualDomain (fun y => (branch y : EReal)) := by
        ext p
        change (p.1 ∈ dualDomain ∧ dual p.1 ≤ _) ↔ (p.1 ∈ dualDomain ∧ (branch p.1 : EReal) ≤ _)
        by_cases hp : p.1 ∈ dualDomain <;> simp [hp, hValue, branch]
      refine ⟨?_, ?_, ?_⟩
      · change Convex ℝ (epigraph dualDomain dual)
        rw [heq]
        exact convexFunctionOn_of_convexOn_real hstrictBranch.convexOn
      · obtain ⟨y, hy⟩ := hne
        exact ⟨(y, branch y), hy, (hValue y hy).le⟩
      · intro y hy
        rw [hValue y hy]
        exact EReal.coe_ne_bot _
    refine ⟨hne, hopen, hconv, fun y hy => (hValue y hy).symm ▸ EReal.coe_ne_top _,
      hstrict.congr (fun y hy => congrArg EReal.toReal (hagree hy)), hproper',
      gradDual, hsupport, ?_, hblowup⟩
    intro y z hy hz
    have hdiff : DifferentiableAt ℝ branch y := by
      have h₀ : 0 < -2 * y 0 := by linarith [hy.1]
      have hden : 0 < Real.sqrt (-2 * y 0) - y 1 := sub_pos.mpr hy.2
      have hsqrt : DifferentiableAt ℝ (fun w : Fin 2 → ℝ => Real.sqrt (-2 * w 0)) y :=
        DifferentiableAt.sqrt (by fun_prop) h₀.ne'
      simpa only [branch, one_div, Pi.inv_def, Pi.sub_def] using
        (hsqrt.sub (differentiable_apply 1).differentiableAt).inv hden.ne'
    have huniq (g : Module.Dual ℝ (Fin 2 → ℝ)) (hg : g ∈ subgradientInequalitySet dual y) :
        ∀ d, g d = fderiv ℝ branch y d := by
      let gCL : (Fin 2 → ℝ) →L[ℝ] ℝ := ⟨g, g.continuous_of_finiteDimensional⟩
      have hmin : IsLocalMin (fun w => branch w - gCL (w - y)) y := by
        filter_upwards [hopen.mem_nhds hy] with w hw
        have h := hg w
        rw [hValue y hy, hValue w hw, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        simpa [branch, gCL, le_sub_iff_add_le] using h
      have hzero := hmin.hasFDerivAt_eq_zero (hdiff.hasFDerivAt.sub
        (gCL.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)))
      intro d
      exact (sub_eq_zero.mp (show fderiv ℝ branch y d - g d = 0 by
        simpa [gCL] using DFunLike.congr_fun hzero d)).symm
    apply (dotProductEquiv ℝ (Fin 2)).injective
    apply LinearMap.ext
    intro d
    exact (huniq _ hz d).trans (huniq _ (hsupport y hy) d).symm
  · have hleft : ∀ ⦃x⦄, x ∈ primalQuadrant → inverseGradient (gradient x) = x := by
      intro x hx
      have hy := gradient_mem_dualDomain hx
      obtain ⟨hmem, hright⟩ := inverseGradient_mem_and_right_inv hy
      have hsub := gradient_mem_subgradient hmem
      rw [hright] at hsub
      have hy' : gradient x ∈ interior (effectiveDomain Set.univ (fenchelConjugate primal)) :=
        hDualInterior ▸ hy
      exact (hgradStarUnique hy' ((hswap _ _).mp hsub)).trans
        (hgradStarUnique hy' ((hswap _ _).mp (gradient_mem_subgradient hx))).symm
    have hforwardTarget : forward.target = dualDomain := himage
    let witness := InvolutiveLegendreTransformationOn.ofInverse forward inverseGradient hleft
      (fun _ hy => (inverseGradient_mem_and_right_inv (hforwardTarget ▸ hy)).1)
      (fun _ hy => (inverseGradient_mem_and_right_inv (hforwardTarget ▸ hy)).2)
    exact ⟨witness, himage, rfl, rfl, hagree⟩

end ReasLib.QuadraticOverLinearMinusSqrt
