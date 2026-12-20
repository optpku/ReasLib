/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.UniformConvexity
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-order bounds for uniformly convex functions

The derivative within the domain gives an affine lower bound with an additional
term given by the modulus of uniform convexity. For a positive power modulus,
the error above the affine tangent is also bounded by a dual power of the norm
of the difference of the two within-set gradients. The module packages the
uniform power lower bound for differentiable functions on closed convex domains.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 4.
-/

public section

open scoped Gradient

namespace UniformConvexOn

/-- A Fréchet derivative within the domain of a uniformly convex function gives an affine
lower support at every feasible point, with the modulus evaluated at the distance from
the base point. -/
theorem lower_tangent_of_hasFDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {φ : ℝ → ℝ} {d : E → ℝ} {x y : E} {D : E →L[ℝ] ℝ}
    (huniform : UniformConvexOn Q φ d)
    (hderiv : HasFDerivWithinAt d D Q x) (hx : x ∈ Q) (hy : y ∈ Q) :
    d x + D (y - x) + φ ‖y - x‖ ≤ d y := by
  let seg : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  let fseg : ℝ → ℝ := d ∘ seg
  let c : ℝ := φ ‖y - x‖
  have hmaps : Set.MapsTo seg (Set.Icc (0 : ℝ) 1) Q := huniform.1.mapsTo_lineMap hx hy
  have hderiv_seg : HasDerivWithinAt fseg (D (y - x)) (Set.Icc (0 : ℝ) 1) 0 :=
    hderiv.comp_hasDerivWithinAt_of_eq (x := (0 : ℝ))
      AffineMap.hasDerivWithinAt_lineMap hmaps
      (AffineMap.lineMap_apply_zero x y).symm
  have hslope_bound :
      ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 → t ≠ 0 →
        slope fseg 0 t ≤ d y - d x - (1 - t) * c := by
    intro t ht ht0
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have huniform_t := huniform.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hchord : fseg t ≤ (1 - t) * d x + t * d y - (1 - t) * t * c := by
      simpa only [fseg, Function.comp_apply, seg, AffineMap.lineMap_apply_module,
        smul_eq_mul, c, norm_sub_rev x y] using huniform_t
    have hnum : fseg t - d x ≤ t * (d y - d x - (1 - t) * c) := by
      calc
        fseg t - d x ≤ ((1 - t) * d x + t * d y - (1 - t) * t * c) - d x :=
          sub_le_sub_right hchord (d x)
        _ = t * (d y - d x - (1 - t) * c) := by ring
    have hbase : fseg 0 = d x := by simp [fseg, seg]
    rw [slope_def_field, sub_zero, hbase, div_le_iff₀ ht_pos, mul_comm _ t]
    exact hnum
  have hslope_tendsto :
      Filter.Tendsto (slope fseg 0)
        (nhdsWithin 0 (Set.Icc (0 : ℝ) 1 \ {0})) (nhds (D (y - x))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv_seg
  have hright_tendsto :
      Filter.Tendsto (fun t : ℝ ↦ d y - d x - (1 - t) * c)
        (nhdsWithin 0 (Set.Icc (0 : ℝ) 1 \ {0})) (nhds (d y - d x - c)) := by
    have hcont : Continuous fun t : ℝ ↦ d y - d x - (1 - t) * c :=
      continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)
    have hcont0 : ContinuousAt (fun t : ℝ ↦ d y - d x - (1 - t) * c) 0 := hcont.continuousAt
    simpa only [sub_zero, one_mul] using tendsto_nhdsWithin_of_tendsto_nhds hcont0.tendsto
  let u : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    dsimp [u]
    constructor
    · positivity
    · have hn : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      simpa only [one_div] using inv_le_one_of_one_le₀ hn
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := by
    intro n
    dsimp [u]
    positivity
  have hu_tendsto :
      Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Icc (0 : ℝ) 1 \ {0})) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Filter.Eventually.of_forall fun n ↦ ⟨hu_mem n, hu_ne n⟩
  have hlimit : D (y - x) ≤ d y - d x - c :=
    le_of_tendsto_of_tendsto' (hslope_tendsto.comp hu_tendsto) (hright_tendsto.comp hu_tendsto)
      fun n ↦ hslope_bound (hu_mem n) (hu_ne n)
  change d x + D (y - x) + c ≤ d y
  linarith only [hlimit]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Q : Set E} {p : ℝ} {d : E → ℝ}

/-- A function uniformly convex with a power modulus lies above the tangent plane from any
within-set gradient at a feasible base point, with the power remainder. -/
theorem lower_tangent_power_of_hasGradientWithinAt
    {σp : ℝ}
    (huniform : UniformConvexOn Q (uniformConvexPowerModulus σp p) d)
    (x : E) (hx : x ∈ Q) (g : E) (hgrad : HasGradientWithinAt d g Q x) (y : E) (hy : y ∈ Q) :
    d y ≥ d x + inner ℝ g (y - x) + uniformConvexPowerModulus σp p ‖y - x‖ := by
  simpa only [ge_iff_le, InnerProductSpace.toDual_apply_apply] using
    huniform.lower_tangent_of_hasFDerivWithinAt hgrad.hasFDerivWithinAt hx hy

/-- A function uniformly convex with a power modulus and differentiable within its domain at
a feasible base point lies above the tangent plane from its within-set gradient there, with
the power remainder. -/
theorem lower_tangent_power
    {σp : ℝ}
    (huniform : UniformConvexOn Q (uniformConvexPowerModulus σp p) d)
    (x : E) (hx : x ∈ Q) (hdiff : DifferentiableWithinAt ℝ d Q x) (y : E) (hy : y ∈ Q) :
    d y ≥ d x + inner ℝ (gradientWithin d Q x) (y - x) +
      uniformConvexPowerModulus σp p ‖y - x‖ :=
  huniform.lower_tangent_power_of_hasGradientWithinAt
    x hx (gradientWithin d Q x) hdiff.hasGradientWithinAt y hy

variable {σp : ℝ}

private theorem weighted_young_gap_le
    (hp : 1 < p)
    (hσp : 0 < σp)
    {a b : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    a * b - ((1 / p) * σp * b ^ p) ≤
      ((p - 1) / p) * (1 / σp) ^ (1 / (p - 1)) * a ^ (p / (p - 1)) := by
  have hp_ne : p ≠ 0 := by positivity
  let q : ℝ := Real.conjExponent p
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  let σroot : ℝ := σp ^ (1 / p)
  have hσroot_nonneg : 0 ≤ σroot := by
    dsimp [σroot]
    exact Real.rpow_nonneg hσp.le _
  have hσroot_ne : σroot ≠ 0 := by
    dsimp [σroot]
    positivity
  have hyoung := Real.young_inequality_of_nonneg
    (show 0 ≤ σroot * b by positivity)
    (show 0 ≤ a / σroot by positivity) hpq
  have hσroot_pow : σroot ^ p = σp := by
    dsimp [σroot]
    simpa [one_div] using Real.rpow_inv_rpow hσp.le hp_ne
  have hfirst : (σroot * b) ^ p / p = ((1 / p) * σp * b ^ p) := by
    rw [div_eq_mul_inv, Real.mul_rpow hσroot_nonneg hb, hσroot_pow]
    ring
  have hq_inv : q⁻¹ = (p - 1) / p := by
    dsimp [q, Real.conjExponent]
    field_simp [hp_ne, sub_ne_zero.mpr hp.ne']
  have hexp : (1 / p) * (p / (p - 1)) = 1 / (p - 1) := by
    field_simp [hp_ne, sub_ne_zero.mpr hp.ne']
  have hσroot_rpow_q : σroot ^ q = σp ^ (1 / (p - 1)) := by
    calc
      σroot ^ q = σp ^ ((1 / p) * (p / (p - 1))) := by
        dsimp [σroot, q, Real.conjExponent]
        rw [Real.rpow_mul hσp.le]
      _ = σp ^ (1 / (p - 1)) := by
        rw [hexp]
  have hinv : (σp ^ (1 / (p - 1)))⁻¹ = (1 / σp) ^ (1 / (p - 1)) := by
    simpa [one_div] using (Real.inv_rpow hσp.le (1 / (p - 1))).symm
  have hsecond : (a / σroot) ^ q / q =
      ((p - 1) / p) * (1 / σp) ^ (1 / (p - 1)) * a ^ (p / (p - 1)) := by
    rw [Real.div_rpow ha hσroot_nonneg, div_eq_mul_inv, div_eq_mul_inv,
      hq_inv, hσroot_rpow_q, hinv]
    dsimp [q, Real.conjExponent]
    ring
  have hleft : σroot * b * (a / σroot) = a * b := by
    field_simp [σroot, hσroot_ne]
  rw [hleft, hfirst, hsecond] at hyoung
  linarith

/-- For a uniformly convex function with positive power modulus and exponent `p > 1`,
the gap relative to an arbitrary comparison vector `gx` at a feasible point `x` is
bounded by the dual power of its distance from a within-set gradient `gy` at `y`. -/
private theorem comparison_gap_le_gradient_sub_rpow
    (huc : UniformConvexOn Q (uniformConvexPowerModulus σp p) d)
    (hp : 1 < p)
    (hσp : 0 < σp)
    {x y gx gy : E}
    (hx : x ∈ Q)
    (hy : y ∈ Q)
    (hdy : HasGradientWithinAt d gy Q y) :
    d y - d x - inner ℝ gx (y - x) ≤
      ((p - 1) / p) * Real.rpow (1 / σp) (1 / (p - 1)) *
        Real.rpow ‖gy - gx‖ (p / (p - 1)) := by
  have hlower :=
    huc.lower_tangent_power_of_hasGradientWithinAt y hy gy hdy x hx
  have hsub : x - y = -(y - x) := by
    simp [sub_eq_add_neg]
  rw [hsub, inner_neg_right, norm_neg] at hlower
  have hdyx :
      d y - d x ≤ inner ℝ gy (y - x) - uniformConvexPowerModulus σp p ‖y - x‖ := by
    linarith
  have hgap :
      d y - d x - inner ℝ gx (y - x) ≤
        inner ℝ (gy - gx) (y - x) -
          uniformConvexPowerModulus σp p ‖y - x‖ := by
    calc
      d y - d x - inner ℝ gx (y - x)
          ≤ (inner ℝ gy (y - x) - uniformConvexPowerModulus σp p ‖y - x‖) -
              inner ℝ gx (y - x) := by
            linarith
      _ = inner ℝ (gy - gx) (y - x) - uniformConvexPowerModulus σp p ‖y - x‖ := by
        rw [inner_sub_left]
        ring
  have hinner :
      inner ℝ (gy - gx) (y - x) - uniformConvexPowerModulus σp p ‖y - x‖ ≤
        ((p - 1) / p) * Real.rpow (1 / σp) (1 / (p - 1)) *
          Real.rpow ‖gy - gx‖ (p / (p - 1)) := by
    have hnorm :
        inner ℝ (gy - gx) (y - x) ≤ ‖gy - gx‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    calc
      inner ℝ (gy - gx) (y - x) - uniformConvexPowerModulus σp p ‖y - x‖
          ≤ ‖gy - gx‖ * ‖y - x‖ - uniformConvexPowerModulus σp p ‖y - x‖ := by
            linarith
      _ ≤ ((p - 1) / p) * Real.rpow (1 / σp) (1 / (p - 1)) *
            Real.rpow ‖gy - gx‖ (p / (p - 1)) := by
          simpa [uniformConvexPowerModulus] using
            weighted_young_gap_le hp hσp (norm_nonneg _) (norm_nonneg _)
  exact hgap.trans hinner

/-- For a function uniformly convex with modulus `r ↦ (1 / p) * σp * r ^ p`,
where `1 < p` and `0 < σp`, the Bregman gap between feasible points `x` and `y`
is bounded by the dual power of the norm of the difference of their within-set gradients,
assuming differentiability within the domain at both points. -/
theorem tangent_gap_le_gradientWithin_sub_rpow
    (huc : UniformConvexOn Q (uniformConvexPowerModulus σp p) d)
    (hp : 1 < p)
    (hσp : 0 < σp)
    {x y : E}
    (hx : x ∈ Q)
    (hy : y ∈ Q)
    (_hdx : DifferentiableWithinAt ℝ d Q x)
    (hdy : DifferentiableWithinAt ℝ d Q y) :
    d y - d x - inner ℝ (gradientWithin d Q x) (y - x) ≤
      ((p - 1) / p) * Real.rpow (1 / σp) (1 / (p - 1)) *
        Real.rpow ‖gradientWithin d Q y - gradientWithin d Q x‖ (p / (p - 1)) :=
  comparison_gap_le_gradient_sub_rpow huc hp hσp hx hy hdy.hasGradientWithinAt

end UniformConvexOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Q : Set E} {p : ℝ} {d : E → ℝ}

/-- A degree-`p` power lower support requires `p ≥ 2`, a closed convex domain, differentiability
within that domain, and one positive coefficient `σp` for the remainder
`(1 / p) * σp * ‖y - x‖^p` in the within-gradient support inequality at every feasible pair. -/
def HasUniformConvexPowerSupport (Q : Set E) (p : ℝ) (d : E → ℝ) : Prop :=
  2 ≤ p ∧
    IsClosed Q ∧
    Convex ℝ Q ∧
    DifferentiableOn ℝ d Q ∧
    ∃ σp > 0,
      ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
        d y ≥ d x + inner ℝ (gradientWithin d Q x) (y - x) +
          uniformConvexPowerModulus σp p ‖y - x‖

/-- Degree-`p` power support is equivalent to the degree bound, closedness, convexity,
within-set differentiability, and an all-pairs lower-support inequality with one positive
power coefficient. -/
theorem hasUniformConvexPowerSupport_iff :
    HasUniformConvexPowerSupport Q p d ↔
      2 ≤ p ∧
        IsClosed Q ∧
        Convex ℝ Q ∧
        DifferentiableOn ℝ d Q ∧
        ∃ σp > 0,
          ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
            d y ≥ d x + inner ℝ (gradientWithin d Q x) (y - x) +
              uniformConvexPowerModulus σp p ‖y - x‖ :=
  Iff.rfl

/-- Degree-`p` power support supplies a positive coefficient that works in the lower-support
inequality for every feasible pair. -/
theorem HasUniformConvexPowerSupport.lowerTangentPowerFact
    (h : HasUniformConvexPowerSupport Q p d) :
    Fact
      (∃ σp > 0,
        ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
          d y ≥ d x + inner ℝ (gradientWithin d Q x) (y - x) +
            uniformConvexPowerModulus σp p ‖y - x‖) :=
  ⟨(hasUniformConvexPowerSupport_iff.mp h).2.2.2.2⟩

/-- Uniform convexity with a fixed power modulus gives the corresponding lower-support inequality
for every feasible pair when the function is differentiable within its domain. -/
theorem uniformConvexOn_imp_lower_tangent_power
    {σp : ℝ}
    (hd : DifferentiableOn ℝ d Q) :
    UniformConvexOn Q (uniformConvexPowerModulus σp p) d →
      ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
        d y ≥ d x + inner ℝ (gradientWithin d Q x) (y - x) +
          uniformConvexPowerModulus σp p ‖y - x‖ := by
  intro huniform x y hx hy
  exact huniform.lower_tangent_power x hx (hd x hx) y hy

/-- On a closed domain where the function is differentiable, uniform convexity with a positive
power coefficient of degree `p ≥ 2` implies degree-`p` power lower support. -/
theorem hasUniformConvexPowerSupport_of_uniformConvexOn
    (hQ_closed : IsClosed Q)
    (hd : DifferentiableOn ℝ d Q) :
    (2 ≤ p ∧ ∃ σp > 0, UniformConvexOn Q (uniformConvexPowerModulus σp p) d) →
      HasUniformConvexPowerSupport Q p d := by
  rintro ⟨hp, σp, hσp, huniform⟩
  apply hasUniformConvexPowerSupport_iff.mpr
  exact ⟨hp, hQ_closed, huniform.1, hd, σp, hσp, uniformConvexOn_imp_lower_tangent_power hd huniform⟩
