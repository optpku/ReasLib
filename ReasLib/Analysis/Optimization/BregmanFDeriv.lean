/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bregman divergence via the Fréchet derivative

For a real potential on a finite-dimensional real normed space,
`bregmanDivergence d z x` subtracts the affine approximation at `z` from the
value at `x`. On a convex set where the potential is differentiable and
strongly convex with modulus `σ`, this gap is at least
`(σ / 2) * ‖x - z‖²`. The bound follows by taking a one-sided limit of
secant slopes along the segment from `z` to `x`.
-/

@[expose] public section

open scoped Topology
open Filter

namespace ReasLib

/-- The base-first Bregman divergence is the gap between the value of a real potential at
x and its affine approximation at z evaluated at x. -/
noncomputable def bregmanDivergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : E → ℝ) (z x : E) : ℝ :=
  d x - d z - (fderiv ℝ d z) (x - z)

/-- Expand the Bregman distance using the Fréchet derivative. -/
lemma bregmanDivergence_eq_sub_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : E → ℝ) (z x : E) :
    bregmanDivergence d z x = d x - d z - (fderiv ℝ d z) (x - z) :=
  rfl

/-- Secant slope bound along the segment from `z` to `x` under strong convexity. -/
private lemma strongConvexOn_secant_slope_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {d : E → ℝ} {σ : ℝ} (hconv : StrongConvexOn Q σ d) {z x : E}
    (hz : z ∈ Q) (hx : x ∈ Q) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t⁻¹ * (d (z + t • (x - z)) - d z) ≤
      (d x - d z) - (1 - t) * ((σ / 2) * ‖x - z‖ ^ (2 : ℕ)) := by
  have ht0 : 0 < t := ht.1
  have ha : 0 ≤ 1 - t := by linarith [ht.2]
  have hb : 0 ≤ t := le_of_lt ht0
  have hab : (1 - t) + t = 1 := by ring
  set C : ℝ := (σ / 2) * ‖x - z‖ ^ (2 : ℕ)
  have hline : (1 - t) • z + t • x = z + t • (x - z) := by
    calc
      (1 - t) • z + t • x = (1 : ℝ) • z - t • z + t • x := by
        simp [sub_smul]
      _ = z + t • (x - z) := by
        simp [sub_eq_add_neg, add_comm, add_left_comm]
  have hineq' :
      d (z + t • (x - z)) ≤ (1 - t) * d z + t * d x - (1 - t) * t * C := by
    have hineq := hconv.2
    have := hineq (x := z) hz (y := x) hx (a := 1 - t) (b := t) ha hb hab
    simpa [hline, smul_eq_mul, norm_sub_rev, C, mul_comm, mul_left_comm, mul_assoc]
      using this
  have hineq'' :
      d (z + t • (x - z)) - d z ≤ t * (d x - d z) - (1 - t) * t * C := by
    linarith
  have hineq''' :
      d (z + t • (x - z)) - d z ≤ t * ((d x - d z) - (1 - t) * C) := by
    have hfact :
        t * ((d x - d z) - (1 - t) * C) =
          t * (d x - d z) - (1 - t) * t * C := by
      ring
    simpa [hfact] using hineq''
  have hdiv :
      (d (z + t • (x - z)) - d z) / t ≤ (d x - d z) - (1 - t) * C := by
    exact (div_le_iff₀ ht0).2 (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hineq''')
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, C] using hdiv

/-- Derivative of `t ↦ d (z + t • (x - z))` at `t = 0`. -/
private lemma hasDerivAt_bregman_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E → ℝ} {z x : E} (hdiffz : DifferentiableAt ℝ d z) :
    HasDerivAt (fun t : ℝ => d (z + t • (x - z))) ((fderiv ℝ d z) (x - z)) 0 := by
  have hInner : HasDerivAt (fun t : ℝ => z + t • (x - z)) (x - z) 0 := by
    simpa using
      (HasDerivAt.const_add z ((hasDerivAt_id (0 : ℝ)).smul_const (x - z)))
  have hF : HasFDerivAt d (fderiv ℝ d z) z := by
    simpa using hdiffz.hasFDerivAt
  have hF' : HasFDerivAt d (fderiv ℝ d z) (z + (0 : ℝ) • (x - z)) := by
    simpa using hF
  exact HasFDerivAt.comp_hasDerivAt (x := 0) hF' hInner

/-- Convert a right-hand secant bound into a bound on the derivative. -/
private lemma deriv_le_of_secant_bound_nhdsGT {φ g : ℝ → ℝ} {φ' G : ℝ}
    (hderiv : HasDerivAt φ φ' 0)
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t⁻¹ * (φ t - φ 0) ≤ g t)
    (hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 G)) :
    φ' ≤ G := by
  have hslopes :
      Tendsto (fun t => t⁻¹ * (φ t - φ 0)) (𝓝[>] (0 : ℝ)) (𝓝 φ') := by
    simpa [smul_eq_mul, add_comm, add_left_comm, add_assoc] using
      (hderiv.tendsto_slope_zero_right (x := 0))
  have hEvent : (fun t => t⁻¹ * (φ t - φ 0)) ≤ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hbound t ht
  exact le_of_tendsto_of_tendsto hslopes hlim hEvent

/-- On a set where the potential is differentiable and σ-strongly convex, its Bregman
divergence from z to x is at least (σ/2) * ‖x - z‖². -/
theorem bregmanDivergence_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {d : E → ℝ} {σ : ℝ}
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hconv : StrongConvexOn Q σ d) :
    ∀ z ∈ Q, ∀ x ∈ Q,
      bregmanDivergence d z x ≥ (1 / 2 : ℝ) * σ * ‖x - z‖ ^ (2 : ℕ) := by
  intro z hz x hx
  set φ : ℝ → ℝ := fun t => d (z + t • (x - z))
  set C : ℝ := (σ / 2) * ‖x - z‖ ^ (2 : ℕ)
  have hderiv : HasDerivAt φ ((fderiv ℝ d z) (x - z)) 0 := by
    simpa [φ] using hasDerivAt_bregman_line (z := z) (x := x) (hdiffz := hdiff z hz)
  have hbound :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, t⁻¹ * (φ t - φ 0) ≤
        (d x - d z) - (1 - t) * C := by
    intro t ht
    simpa [φ, C] using
      (strongConvexOn_secant_slope_bound (hconv := hconv) hz hx ht)
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    exact tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)
      (l := 𝓝 (0 : ℝ)) tendsto_id
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hId)
  have hmul : Tendsto (fun t : ℝ => (1 - t) * C) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    simpa using (h1.mul tendsto_const_nhds)
  have hlim :
      Tendsto (fun t => (d x - d z) - (1 - t) * C) (𝓝[>] (0 : ℝ))
        (𝓝 ((d x - d z) - C)) := by
    simpa using (tendsto_const_nhds.sub hmul)
  have hle :
      (fderiv ℝ d z) (x - z) ≤ (d x - d z) - C := by
    exact
      (deriv_le_of_secant_bound_nhdsGT (φ := φ) (g := fun t =>
        (d x - d z) - (1 - t) * C) (φ' := (fderiv ℝ d z) (x - z)) (G := (d x - d z) - C)
        hderiv hbound hlim)
  have hle' : d x - d z - (fderiv ℝ d z) (x - z) ≥ C := by
    linarith
  have hC : C = (1 / 2 : ℝ) * σ * ‖x - z‖ ^ (2 : ℕ) := by
    simp [C, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hfinal :
      bregmanDivergence d z x ≥ C := by
    simpa [bregmanDivergence_eq_sub_fderiv] using hle'
  simpa [hC] using hfinal

end ReasLib
