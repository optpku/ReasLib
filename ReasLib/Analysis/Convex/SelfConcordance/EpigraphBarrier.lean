/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExpEpigraph
public import ReasLib.Analysis.Convex.NegativeLogEpigraph
public import ReasLib.Analysis.Convex.SelfConcordance.Affine
public import ReasLib.Analysis.Convex.SelfConcordance.SublevelBarrier
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import ReasLib.Analysis.Convex.SelfConcordance.NegativeLog
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Logarithmic barriers on strict epigraphs

Adding `-log (t - f x)` to a standard self-concordant function `f` gives a
standard self-concordant function on its strict epigraph in the Hilbert
product. If the base has barrier parameter `ν`, the resulting epigraph
barrier has parameter `ν + 1`.

The module constructs parameter-two barriers on the interiors of the
negative-logarithm and exponential epigraphs. The latter is obtained by
pulling back the former along `(x, t) ↦ (t, -x)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

noncomputable section

open Set
open scoped Gradient

namespace ConvexAnalysis

open scoped HessianLocalNorm

universe u

variable {E : Type u}

/-- The strict epigraph of `f` restricted to `dom` consists of pairs `(x, t)` with
`x ∈ dom` and `f x < t`. -/
@[expose] def strictConstrainedEpigraph (dom : Set E) (f : E → ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ dom ∧ f p.1 < p.2}

/-- Membership in the strict constrained epigraph requires domain membership in the first
coordinate and a strict upper bound in the second. -/
@[simp] theorem mem_strictConstrainedEpigraph_iff
    {dom : Set E} {f : E → ℝ} {p : E × ℝ} :
    p ∈ strictConstrainedEpigraph dom f ↔ p.1 ∈ dom ∧ f p.1 < p.2 :=
  Iff.rfl

/-- The epigraph logarithmic barrier adds the negative logarithm of the slack `t - f x`
to the base objective `f x`. -/
@[expose] def epigraphLogBarrier (f : E → ℝ) : E × ℝ → ℝ :=
  fun p ↦ f p.1 + sublevelLogBarrier (fun q : E × ℝ ↦ f q.1 - q.2) 0 p

/-- At any pair, the epigraph logarithmic barrier evaluates to the base objective minus the
logarithm of the second coordinate's excess over it. -/
@[simp] theorem epigraphLogBarrier_apply (f : E → ℝ) (p : E × ℝ) :
    epigraphLogBarrier f p = f p.1 - Real.log (p.2 - f p.1) := by
  simp [epigraphLogBarrier, sub_eq_add_neg, add_comm]

/-- At every real pair `(x, t)`, the epigraph logarithmic barrier of the negative logarithm
equals `-Real.log x - Real.log (Real.log x + t)`. -/
theorem epigraphLogBarrier_negLog_apply (x t : ℝ) :
    epigraphLogBarrier (fun y : ℝ ↦ -Real.log y) (x, t) =
      -Real.log x - Real.log (Real.log x + t) := by
  rw [epigraphLogBarrier_apply]
  simp [sub_eq_add_neg, add_comm]

/-- The nonnegative cubic expression in `√a`, `b`, and `u` is bounded by
twice the cube of `√(a + b + u²)`. -/
private theorem normalizedCubicPositiveBound
    {a b u : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hu : 0 ≤ u) :
    2 * (Real.sqrt a) ^ (3 : ℕ) + 3 * Real.sqrt a * b + 3 * u * b + 2 * u ^ (3 : ℕ) ≤
      2 * (Real.sqrt (a + b + u ^ (2 : ℕ))) ^ (3 : ℕ) := by
  let p := Real.sqrt a
  let s := a + b + u ^ (2 : ℕ)
  let t := p + u
  let r := Real.sqrt s
  have hp : 0 ≤ p := by
    exact Real.sqrt_nonneg a
  have hs : 0 ≤ s := by
    dsimp [s]
    nlinarith
  have hr : 0 ≤ r := by
    dsimp [r]
    exact Real.sqrt_nonneg s
  have hs_eq : s = p ^ (2 : ℕ) + b + u ^ (2 : ℕ) := by
    -- Rewrite the total second-order term in the variables `p = sqrt a` and `u`.
    have ha_sq : a = p ^ (2 : ℕ) := by
      dsimp [p]
      symm
      simpa using Real.sq_sqrt ha
    dsimp [s]
    nlinarith [ha_sq]
  have ht_eq :
      t * (3 * s - t ^ (2 : ℕ)) =
        2 * p ^ (3 : ℕ) + 3 * p * b + 3 * b * u + 2 * u ^ (3 : ℕ) := by
    -- The normalized cubic expression factors through the standard scalar identity.
    dsimp [t]
    rw [hs_eq]
    ring
  have hr_sq : r ^ (2 : ℕ) = s := by
    dsimp [r]
    simpa using Real.sq_sqrt hs
  have hfactor :
      2 * r ^ (3 : ℕ) - t * (3 * s - t ^ (2 : ℕ)) =
        (r - t) ^ (2 : ℕ) * (2 * r + t) := by
    -- Factoring against `sqrt s` produces a manifestly nonnegative remainder.
    rw [← hr_sq]
    ring
  have hfactor_nonneg :
      0 ≤ (r - t) ^ (2 : ℕ) * (2 * r + t) := by
    refine mul_nonneg (sq_nonneg _) ?_
    nlinarith [hr, hp, hu]
  have hbase : t * (3 * s - t ^ (2 : ℕ)) ≤ 2 * r ^ (3 : ℕ) := by
    nlinarith [hfactor_nonneg, hfactor]
  calc
    2 * (Real.sqrt a) ^ (3 : ℕ) + 3 * Real.sqrt a * b + 3 * u * b + 2 * u ^ (3 : ℕ)
        = 2 * p ^ (3 : ℕ) + 3 * p * b + 3 * b * u + 2 * u ^ (3 : ℕ) := by
            dsimp [p]
            ring
    _ = t * (3 * s - t ^ (2 : ℕ)) := by
          rw [ht_eq]
    _ ≤ 2 * r ^ (3 : ℕ) := hbase
    _ = 2 * (Real.sqrt (a + b + u ^ (2 : ℕ))) ^ (3 : ℕ) := by
          dsimp [r, s]

/-- For a base second derivative `b ≥ 0` and a third derivative `c` with
`|c| ≤ 2 (√b)³`, the normalized epigraph third derivative is bounded by twice
the three-halves power of the combined second derivative. -/
private theorem epigraphScalarCubicBound
    {b c lam q : ℝ}
    (hb : 0 ≤ b)
    (hlam : 0 ≤ lam)
    (hc : |c| ≤ 2 * (Real.sqrt b) ^ (3 : ℕ)) :
    |(1 + lam) * c - 3 * lam * b * q - 2 * q ^ (3 : ℕ)| ≤
      2 * (Real.sqrt (b + lam * b + q ^ (2 : ℕ))) ^ (3 : ℕ) := by
  have htri :
      |(1 + lam) * c - 3 * lam * b * q - 2 * q ^ (3 : ℕ)| ≤
        |(1 + lam) * c| + |3 * lam * b * q| + |2 * q ^ (3 : ℕ)| := by
    -- Use the triangle inequality twice to separate the three normalized cubic pieces.
    have houter :
        |((1 + lam) * c - 3 * lam * b * q) - 2 * q ^ (3 : ℕ)| ≤
          |(1 + lam) * c - 3 * lam * b * q| + |2 * q ^ (3 : ℕ)| := by
      simpa [sub_eq_add_neg] using
        (abs_sub_le ((1 + lam) * c - 3 * lam * b * q) 0 (2 * q ^ (3 : ℕ)))
    have hinner :
        |(1 + lam) * c - 3 * lam * b * q| ≤ |(1 + lam) * c| + |3 * lam * b * q| := by
      simpa [sub_eq_add_neg] using (abs_sub_le ((1 + lam) * c) 0 (3 * lam * b * q))
    nlinarith
  have hfirst_abs : |(1 + lam) * c| = (1 + lam) * |c| := by
    -- The prefactor `1 + lam` is nonnegative.
    rw [abs_mul, abs_of_nonneg (by linarith [hlam])]
  have hsecond_abs : |3 * lam * b * q| = 3 * lam * b * |q| := by
    -- Only the `q` factor contributes an absolute value.
    calc
      |3 * lam * b * q| = |3| * |lam| * |b| * |q| := by
        rw [abs_mul, abs_mul, abs_mul]
      _ = 3 * lam * b * |q| := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg hlam, abs_of_nonneg hb]
  have hthird_abs : |2 * q ^ (3 : ℕ)| = 2 * |q| ^ (3 : ℕ) := by
    -- The odd power keeps only the absolute value of `q`.
    calc
      |2 * q ^ (3 : ℕ)| = |2| * |q ^ (3 : ℕ)| := by
        rw [abs_mul]
      _ = 2 * |q| ^ (3 : ℕ) := by
        simp [abs_pow]
  let p := Real.sqrt b
  have hp : 0 ≤ p := by
    exact Real.sqrt_nonneg b
  have hb_sq : b = p ^ (2 : ℕ) := by
    dsimp [p]
    symm
    simpa using Real.sq_sqrt hb
  have hscaled_c :
      (1 + lam) * |c| ≤ 2 * (1 + lam) * p ^ (3 : ℕ) := by
    -- Scale the base cubic estimate by the nonnegative factor `1 + lam`.
    have : (1 + lam) * |c| ≤ (1 + lam) * (2 * (Real.sqrt b) ^ (3 : ℕ)) := by
      exact mul_le_mul_of_nonneg_left hc (by linarith)
    simpa [p, mul_assoc, mul_left_comm, mul_comm] using this
  have hfirst_compare :
      2 * (1 + lam) * p ^ (3 : ℕ) ≤ 2 * p ^ (3 : ℕ) + 3 * p * (lam * b) := by
    -- The extra factor `lam` is absorbed into the positive `3 * p * (lam * b)` term.
    calc
      2 * (1 + lam) * p ^ (3 : ℕ) ≤ 2 * p ^ (3 : ℕ) + 3 * lam * p ^ (3 : ℕ) := by
            nlinarith [mul_nonneg hlam (pow_nonneg hp 3)]
      _ = 2 * p ^ (3 : ℕ) + 3 * p * (lam * b) := by
            rw [hb_sq]
            ring
  have hpositive :
      2 * (Real.sqrt b) ^ (3 : ℕ) + 3 * Real.sqrt b * (lam * b) +
          3 * |q| * (lam * b) + 2 * |q| ^ (3 : ℕ) ≤
        2 * (Real.sqrt (b + lam * b + |q| ^ (2 : ℕ))) ^ (3 : ℕ) := by
    -- This is the normalized positive cubic bound from the source factorization.
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      normalizedCubicPositiveBound
        (a := b)
        (b := lam * b)
        (u := |q|)
        hb
        (mul_nonneg hlam hb)
        (abs_nonneg q)
  have hsum :
      (1 + lam) * |c| + 3 * lam * b * |q| + 2 * |q| ^ (3 : ℕ) ≤
        2 * (Real.sqrt b) ^ (3 : ℕ) + 3 * Real.sqrt b * (lam * b) +
          3 * |q| * (lam * b) + 2 * |q| ^ (3 : ℕ) := by
    -- Replace the scaled `|c|` term by the positive expression handled by the factorization.
    have hcompare :
        2 * (1 + lam) * p ^ (3 : ℕ) + 3 * lam * b * |q| + 2 * |q| ^ (3 : ℕ) ≤
          2 * p ^ (3 : ℕ) + 3 * p * (lam * b) + 3 * |q| * (lam * b) + 2 * |q| ^ (3 : ℕ) := by
      nlinarith [hfirst_compare]
    nlinarith [hscaled_c, hcompare]
  calc
    |(1 + lam) * c - 3 * lam * b * q - 2 * q ^ (3 : ℕ)|
        ≤ |(1 + lam) * c| + |3 * lam * b * q| + |2 * q ^ (3 : ℕ)| := htri
    _ = (1 + lam) * |c| + 3 * lam * b * |q| + 2 * |q| ^ (3 : ℕ) := by
          rw [hfirst_abs, hsecond_abs, hthird_abs]
    _ ≤ 2 * (Real.sqrt b) ^ (3 : ℕ) + 3 * Real.sqrt b * (lam * b) +
          3 * |q| * (lam * b) + 2 * |q| ^ (3 : ℕ) := hsum
    _ ≤ 2 * (Real.sqrt (b + lam * b + |q| ^ (2 : ℕ))) ^ (3 : ℕ) := hpositive
    _ = 2 * (Real.sqrt (b + lam * b + q ^ (2 : ℕ))) ^ (3 : ℕ) := by
          rw [sq_abs]

/-- The strict zero sublevel of a continuous gap on an open strip is open. -/
private theorem strictEpigraphPreimage_isOpen [NormedAddCommGroup E]
    {strip : Set (WithLp 2 (E × ℝ))} {gap : WithLp 2 (E × ℝ) → ℝ}
    (hopen : IsOpen strip) (hgap : ContinuousOn gap strip) :
    IsOpen {p ∈ strip | gap p < 0} :=
  hgap.isOpen_inter_preimage hopen isOpen_Iio

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The logarithmic slack term is `C³` at points where the gap is `C³` and strictly negative. -/
private theorem epigraphSlackBarrier_contDiffAt
    {gap : WithLp 2 (E × ℝ) → ℝ} {p : WithLp 2 (E × ℝ)}
    (hgap : ContDiffAt ℝ 3 gap p) (hp : gap p < 0) :
    ContDiffAt ℝ 3 (sublevelLogBarrier gap 0) p := by
  have hslack : ContDiffAt ℝ 3 (fun q ↦ -gap q) p := hgap.neg
  have hformula : sublevelLogBarrier gap 0 = (fun t : ℝ ↦ -Real.log t) ∘ (fun q ↦ -gap q) := by
    funext q
    simp only [sublevelLogBarrier_apply, zero_sub, Function.comp_apply]
  rw [hformula]
  exact (Real.contDiffAt_log.2 (neg_pos.mpr hp).ne').neg.comp p hslack

variable [CompleteSpace E]

/-- Subtracting the second coordinate shifts the first derivative by its negative while
preserving the second and third directional derivatives. -/
private theorem epigraphGap_directionalDerivatives
    {strip : Set (WithLp 2 (E × ℝ))} {base gap : WithLp 2 (E × ℝ) → ℝ}
    (hbase : IsStandardSelfConcordantOn strip base)
    (hgap : IsStandardSelfConcordantOn strip gap)
    (hgap_eq : gap = fun p ↦ base p - WithLp.sndL 2 ℝ E ℝ p)
    {p : WithLp 2 (E × ℝ)} (hp : p ∈ strip) (u : WithLp 2 (E × ℝ)) :
    inner ℝ (∇ gap p) u = inner ℝ (∇ base p) u - WithLp.sndL 2 ℝ E ℝ u ∧
      secondDirectionalDerivative gap p u = secondDirectionalDerivative base p u ∧
      thirdDirectionalDerivative gap p u = thirdDirectionalDerivative base p u := by
  let snd := WithLp.sndL 2 ℝ E ℝ
  have hline : ContDiffAt ℝ 3 (fun t : ℝ ↦ p + t • u) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hp₀ : ContDiffAt ℝ 3 base (p + (0 : ℝ) • u) := by
    simpa using hbase.contDiffOn.contDiffAt (hbase.isOpen_domain.mem_nhds hp)
  have hbaseLine : ContDiffAt ℝ 3 (directionalSlice base p u) 0 := hp₀.comp 0 hline
  have hsndLine : ContDiffAt ℝ 3 (fun t : ℝ ↦ snd p + t * snd u) 0 :=
    contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  have hslice : directionalSlice gap p u =
      directionalSlice base p u - (fun t : ℝ ↦ snd p + t * snd u) := by
    funext t
    simp only [hgap_eq, directionalSlice_apply, Pi.sub_apply, ← show snd = WithLp.sndL 2 ℝ E ℝ from rfl,
      map_add, map_smul, smul_eq_mul]
  have hsndDeriv : HasDerivAt (fun t : ℝ ↦ snd p + t * snd u) (snd u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (snd u)).const_add (snd p)
  have hhigher (n : ℕ) (hn : 2 ≤ n) (hn3 : (n : WithTop ℕ∞) ≤ 3) :
      iteratedDeriv n (directionalSlice gap p u) 0 =
        iteratedDeriv n (directionalSlice base p u) 0 := by
    rw [hslice, iteratedDeriv_sub (hbaseLine.of_le hn3) (hsndLine.of_le hn3),
      iteratedDeriv_const_add (by omega) (snd p),
      iteratedDeriv_mul_const_field (fun t : ℝ ↦ t), iteratedDeriv_fun_id]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega]
  refine ⟨?_, hhigher 2 (by decide) (by norm_num), hhigher 3 (by decide) (by norm_num)⟩
  rw [← lineDeriv_eq_inner_gradient_of_mem hgap.isOpen_domain hgap.contDiffOn hp,
    ← lineDeriv_eq_inner_gradient_of_mem hbase.isOpen_domain hbase.contDiffOn hp,
    lineDeriv_eq_deriv_directionalSlice, lineDeriv_eq_deriv_directionalSlice, hslice]
  exact deriv_sub (hbaseLine.differentiableAt (by norm_num)) hsndDeriv.differentiableAt |>.trans
    (by rw [hsndDeriv.deriv])

/-- The second directional derivative of a standard self-concordant function is nonnegative,
and its three-halves power controls the absolute third directional derivative. -/
private theorem baseDirectionalBounds
    {strip : Set (WithLp 2 (E × ℝ))} {base : WithLp 2 (E × ℝ) → ℝ}
    (hbase : IsStandardSelfConcordantOn strip base)
    {p : WithLp 2 (E × ℝ)} (hp : p ∈ strip) (u : WithLp 2 (E × ℝ)) :
    0 ≤ secondDirectionalDerivative base p u ∧
      |thirdDirectionalDerivative base p u| ≤
        2 * (Real.sqrt (secondDirectionalDerivative base p u)) ^ (3 : ℕ) := by
  rw [secondDirectionalDerivative_eq_hessian_quadratic_form_of_mem
    hbase.isOpen_domain hbase.contDiffOn hp,
    thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem hbase.isOpen_domain hbase.contDiffOn hp]
  exact ⟨hbase.hessian_posSemidef hp u, by
    simpa only [hessianLocalNorm_def, NNReal.coe_one, mul_one] using hbase.third_deriv_bound hp u⟩

/-- The third directional derivative of the sum of the base objective and the logarithmic
slack term is bounded by twice the cube of their combined Hessian local norm. -/
private theorem epigraphLogBarrier_thirdDirectionalBound
    {strip : Set (WithLp 2 (E × ℝ))} {base gap : WithLp 2 (E × ℝ) → ℝ}
    (hbase : IsStandardSelfConcordantOn strip base)
    (hgap : IsStandardSelfConcordantOn strip gap)
    (hgap_eq : gap = fun p ↦ base p - WithLp.sndL 2 ℝ E ℝ p)
    {p : WithLp 2 (E × ℝ)} (hp : p ∈ strip) (hp_gap : gap p < 0)
    (u : WithLp 2 (E × ℝ)) :
    |thirdDirectionalDerivative (base + sublevelLogBarrier gap 0) p u| ≤
      2 * ‖u‖[base + sublevelLogBarrier gap 0; p] ^ (3 : ℕ) := by
  let slack := sublevelLogBarrier gap 0
  let s : ℝ := 0 - gap p
  let b := secondDirectionalDerivative base p u
  let c := thirdDirectionalDerivative base p u
  let q := (WithLp.sndL 2 ℝ E ℝ u - inner ℝ (∇ base p) u) / s
  have hs : 0 < s := sub_pos.mpr hp_gap
  obtain ⟨hfirst, hsecond, hthird⟩ := epigraphGap_directionalDerivatives hbase hgap hgap_eq hp u
  have hq : inner ℝ (∇ gap p) u / (0 - gap p) = -q := by
    rw [hfirst]
    dsimp [q, s]
    ring
  have hbaseAt : ContDiffAt ℝ 3 base p :=
    hbase.contDiffOn.contDiffAt (hbase.isOpen_domain.mem_nhds hp)
  have hslackAt : ContDiffAt ℝ 3 slack p := epigraphSlackBarrier_contDiffAt
    (hgap.contDiffOn.contDiffAt (hgap.isOpen_domain.mem_nhds hp)) hp_gap
  have hquad : 0 ≤ inner ℝ u (hessian slack p u) :=
    (sq_nonneg _).trans (hgap.sublevelLogBarrier_hessian_quadraticForm_ge_gradient_sq 0 hp hp_gap)
  have hslackSecond : secondDirectionalDerivative slack p u = (1 / s) * b + q ^ 2 := by
    calc
      secondDirectionalDerivative slack p u = ‖u‖[slack; p] ^ (2 : ℕ) := by
        rw [secondDirectionalDerivative_eq_hessian_quadratic_form (hslackAt.of_le (by norm_num)),
          hessianLocalNorm_def, Real.sq_sqrt hquad]
      _ = (1 / s) * b + q ^ 2 := by
        have h := hgap.sublevelLogBarrier_local_norm_sq (u := u) 0 hp hp_gap
        change ‖u‖[slack; p] ^ (2 : ℕ) = _ at h
        rw [h, hsecond, ← div_pow, hq]
        change b / s + (-q) ^ 2 = _
        ring
  have hslackThird : thirdDirectionalDerivative slack p u =
      c / s - 3 * q * (b / s) - 2 * q ^ 3 := by
    calc
      thirdDirectionalDerivative slack p u = c / s + 3 * (-q) * (b / s) + 2 * (-q) ^ 3 := by
        have h := hgap.sublevelLogBarrier_third_deriv (u := u) 0 hp hp_gap
        rw [hsecond, hthird, hq] at h
        exact h
      _ = _ := by ring
  have hline : ContDiffAt ℝ 3 (fun t : ℝ ↦ p + t • u) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hslices (F : WithLp 2 (E × ℝ) → ℝ) (h : ContDiffAt ℝ 3 F p) :
      ContDiffAt ℝ 3 (directionalSlice F p u) 0 := by
    have h₀ : ContDiffAt ℝ 3 F (p + (0 : ℝ) • u) := by simpa using h
    exact h₀.comp 0 hline
  have hsliceSum : directionalSlice (base + slack) p u =
      directionalSlice base p u + directionalSlice slack p u := rfl
  have hsumSecond : secondDirectionalDerivative (base + slack) p u =
      b + (1 / s) * b + q ^ 2 := by
    unfold secondDirectionalDerivative
    rw [hsliceSum, iteratedDeriv_add ((hslices base hbaseAt).of_le (by norm_num))
      ((hslices slack hslackAt).of_le (by norm_num))]
    change b + secondDirectionalDerivative slack p u = _
    rw [hslackSecond, add_assoc]
  have hsumThird : thirdDirectionalDerivative (base + slack) p u =
      (1 + 1 / s) * c - 3 * (1 / s) * b * q - 2 * q ^ 3 := by
    unfold thirdDirectionalDerivative
    rw [hsliceSum, iteratedDeriv_add (hslices base hbaseAt) (hslices slack hslackAt)]
    change c + thirdDirectionalDerivative slack p u = _
    rw [hslackThird]
    ring
  obtain ⟨hb, hc⟩ := baseDirectionalBounds hbase hp u
  have hsumAt : ContDiffAt ℝ 2 (base + slack) p :=
    (hbaseAt.add hslackAt).of_le (by norm_num)
  change |thirdDirectionalDerivative (base + slack) p u| ≤ 2 * ‖u‖[base + slack; p] ^ (3 : ℕ)
  rw [hsumThird, hessianLocalNorm_def,
    ← secondDirectionalDerivative_eq_hessian_quadratic_form hsumAt, hsumSecond]
  exact epigraphScalarCubicBound hb (one_div_nonneg.mpr hs.le) hc

/-- If `f` is standard self-concordant on `dom`, then
`(x, t) ↦ f x - log (t - f x)` is standard self-concordant on the strict constrained epigraph
in the Hilbert product `WithLp 2 (E × ℝ)`. -/
theorem epigraphLogBarrier_isStandardSelfConcordantOn
    {dom : Set E} {f : E → ℝ} (h : IsStandardSelfConcordantOn dom f) :
    IsStandardSelfConcordantOn
      ((WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹' strictConstrainedEpigraph dom f)
      (epigraphLogBarrier f ∘ WithLp.ofLp) := by
  let fst := WithLp.fstL 2 ℝ E ℝ
  let snd := WithLp.sndL 2 ℝ E ℝ
  let strip := fst ⁻¹' dom
  let base := f ∘ fst
  let gap := fun p ↦ base p - snd p
  let slack := sublevelLogBarrier gap 0
  let epigraph := {p ∈ strip | gap p < 0}
  have hbase : IsStandardSelfConcordantOn strip base := by
    simpa only [ContinuousLinearMap.coe_toContinuousAffineMap] using
      h.comp_continuousAffineMap fst.toContinuousAffineMap
  have hgap : IsStandardSelfConcordantOn strip gap := by
    simpa only [ContinuousLinearMap.coe_toContinuousAffineMap,
      neg_apply, sub_eq_add_neg, gap] using
      hbase.add_continuousAffineMap (-snd).toContinuousAffineMap
  have hepigraph :
      (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹' strictConstrainedEpigraph dom f = epigraph := by
    ext p
    simp [epigraph, strip, gap, base, fst, snd]
  have hsum : epigraphLogBarrier f ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) =
      base + slack := by
    funext p
    simp [base, slack, gap, fst, snd, sub_eq_add_neg, add_comm]
  rw [hepigraph, hsum]
  have hopen : IsOpen epigraph :=
    strictEpigraphPreimage_isOpen hgap.isOpen_domain hgap.contDiffOn.continuousOn
  have hconv : Convex ℝ epigraph := hgap.convexOn.convex_lt 0
  have hsubset : epigraph ⊆ strip := fun _ hp ↦ hp.1
  have hslack : ContDiffOn ℝ 3 slack epigraph := by
    intro p hp
    exact (epigraphSlackBarrier_contDiffAt
      (hgap.contDiffOn.contDiffAt (hgap.isOpen_domain.mem_nhds hp.1)) hp.2).contDiffWithinAt
  have hslackConv : ConvexOn ℝ epigraph slack := by
    refine (convexOn_iff_hessian_quadratic_form_nonneg hopen hconv
      (hslack.of_le (by norm_num))).2 ?_
    intro p hp u
    rw [real_inner_comm]
    exact (sq_nonneg _).trans
      (hgap.sublevelLogBarrier_hessian_quadraticForm_ge_gradient_sq 0 hp.1 hp.2)
  have hsmooth : ContDiffOn ℝ 3 (base + slack) epigraph :=
    (hbase.contDiffOn.mono hsubset).add hslack
  refine ⟨hopen, hsmooth, (hbase.convexOn.subset hsubset hconv).add hslackConv, ?_⟩
  intro p hp u
  change |iteratedFDeriv ℝ 3 (base + slack) p (fun _ ↦ u)| ≤ _
  rw [← thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem hopen hsmooth hp]
  simpa only [NNReal.coe_one, mul_one] using
    epigraphLogBarrier_thirdDirectionalBound hbase hgap rfl hp.1 hp.2 u

/-- If `f` is a `ν`-self-concordant barrier on `dom`, then
`(x, t) ↦ f x - log (t - f x)` is a `(ν + 1)`-self-concordant barrier on
`x ∈ dom` and `f x < t` in the Hilbert product `WithLp 2 (E × ℝ)`. -/
theorem epigraphLogBarrier_isSelfConcordantBarrierOnWith
    {dom : Set E} {ν : NNReal} {f : E → ℝ}
    (h : IsSelfConcordantBarrierOnWith dom ν f) :
    IsSelfConcordantBarrierOnWith
      ((WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹' strictConstrainedEpigraph dom f)
      (ν + 1)
      (epigraphLogBarrier f ∘ WithLp.ofLp) := by
  refine ⟨epigraphLogBarrier_isStandardSelfConcordantOn h.toIsStandardSelfConcordantOn, ?_⟩
  intro p hp u
  let fst := WithLp.fstL 2 ℝ E ℝ
  let snd := WithLp.sndL 2 ℝ E ℝ
  let strip := fst ⁻¹' dom
  let base := f ∘ fst
  let gap := fun q ↦ base q - snd q
  let slack := sublevelLogBarrier gap 0
  have hp_strip : p ∈ strip := hp.1
  have hp_gap : gap p < 0 := sub_neg.mpr hp.2
  have hbase : IsSelfConcordantBarrierOnWith strip ν base := by
    simpa only [ContinuousLinearMap.coe_toContinuousAffineMap] using
      h.comp_continuousAffineMap fst.toContinuousAffineMap
  have hbaseStd := hbase.toIsStandardSelfConcordantOn
  have hgap : IsStandardSelfConcordantOn strip gap := by
    simpa only [ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply, sub_eq_add_neg, gap] using
      hbaseStd.add_continuousAffineMap (-snd).toContinuousAffineMap
  have hsum : epigraphLogBarrier f ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) =
      base + slack := by
    funext q
    simp [base, slack, gap, fst, snd, sub_eq_add_neg, add_comm]
  have hslackQuad : (inner ℝ (∇ slack p) u) ^ 2 ≤ inner ℝ u (hessian slack p u) :=
    hgap.sublevelLogBarrier_hessian_quadraticForm_ge_gradient_sq 0 hp_strip hp_gap
  have hslackBound : 2 * inner ℝ (∇ slack p) u - inner ℝ u (hessian slack p u) ≤ 1 := by
    nlinarith only [hslackQuad, sq_nonneg (inner ℝ (∇ slack p) u - 1)]
  have hbaseAt : ContDiffAt ℝ 2 base p :=
    (hbaseStd.contDiffOn.contDiffAt (hbaseStd.isOpen_domain.mem_nhds hp_strip)).of_le
      (by norm_num)
  have hslackAt : ContDiffAt ℝ 2 slack p :=
    (epigraphSlackBarrier_contDiffAt
      (hgap.contDiffOn.contDiffAt (hgap.isOpen_domain.mem_nhds hp_strip)) hp_gap).of_le
      (by norm_num)
  have hgrad : inner ℝ (∇ (base + slack) p) u =
      inner ℝ (∇ base p) u + inner ℝ (∇ slack p) u := by
    simp only [inner_gradient_left,
      fderiv_add (hbaseAt.differentiableAt (by norm_num))
        (hslackAt.differentiableAt (by norm_num)),
      add_apply]
  have hhess : inner ℝ u (hessian (base + slack) p u) =
      inner ℝ u (hessian base p u) + inner ℝ u (hessian slack p u) := by
    simp only [← real_inner_comm u, hessian_apply_inner, iteratedFDeriv_add_apply hbaseAt hslackAt,
      add_apply]
  rw [hsum, hgrad, hhess, NNReal.coe_add, NNReal.coe_one]
  linarith only [hbase.barrier_parameter_bound hp_strip u, hslackBound]

/-- The function `(x, t) ↦ -Real.log x - Real.log (Real.log x + t)` is a
`2`-self-concordant barrier on the interior of the epigraph of the negative logarithm
restricted to the positive ray, transported to `WithLp 2 (ℝ × ℝ)` by `WithLp.ofLp`. -/
theorem epigraphLogBarrier_negLog_isSelfConcordantBarrierOnWith :
    IsSelfConcordantBarrierOnWith
      ((WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) ⁻¹'
        interior (constrainedEpigraph (Set.Ioi (0 : ℝ))
          (fun y : ℝ ↦ ((-Real.log y : ℝ) : WithTop ℝ))))
      (2 : NNReal)
      (epigraphLogBarrier (fun x : ℝ ↦ -Real.log x) ∘ WithLp.ofLp) := by
  have hdom :
      interior (constrainedEpigraph (Set.Ioi (0 : ℝ))
        (fun y : ℝ ↦ ((-Real.log y : ℝ) : WithTop ℝ))) =
        strictConstrainedEpigraph (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -Real.log x) := by
    ext ⟨x, t⟩
    simp only [mem_interior_constrainedEpigraph_negLog_iff,
      mem_strictConstrainedEpigraph_iff, Set.mem_Ioi]
  have hν : (1 : NNReal) + 1 = 2 := by norm_num
  simpa only [hdom, hν] using
    epigraphLogBarrier_isSelfConcordantBarrierOnWith negLog_isSelfConcordantBarrierOnWith

/-- The exponential epigraph barrier is the total function
`(x, t) ↦ -log t - log (log t - x)`, obtained by pulling back the negative-logarithm
epigraph barrier along `(x, t) ↦ (t, -x)`. -/
@[expose] def expEpigraphBarrier : ℝ × ℝ → ℝ :=
  fun p ↦ epigraphLogBarrier (fun y : ℝ ↦ -Real.log y) (p.2, -p.1)

/-- At every real pair `(x, t)`, the exponential epigraph barrier evaluates to
`-Real.log t - Real.log (Real.log t - x)`. -/
theorem expEpigraphBarrier_apply (x t : ℝ) :
    expEpigraphBarrier (x, t) = -Real.log t - Real.log (Real.log t - x) := by
  simpa only [expEpigraphBarrier, sub_eq_add_neg] using epigraphLogBarrier_negLog_apply t (-x)

/-- The signed quarter-turn `(x, t) ↦ (t, -x)` as a continuous affine map on the Hilbert product. -/
private def expEpigraphAffine : WithLp 2 (ℝ × ℝ) →ᴬ[ℝ] WithLp 2 (ℝ × ℝ) :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap)) :
      WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)).toContinuousAffineMap

/-- In raw coordinates the signed quarter-turn sends the second coordinate to the first
and the negative of the first coordinate to the second. -/
private theorem expEpigraphAffine_apply (z : WithLp 2 (ℝ × ℝ)) :
    (expEpigraphAffine z).ofLp = (z.ofLp.2, -z.ofLp.1) := by
  simp [expEpigraphAffine]

/-- The exponential epigraph barrier agrees pointwise with the negative-logarithm epigraph
barrier evaluated at the signed quarter-turn of the input pair. -/
theorem expEpigraphBarrier_eq_negLog_pullback (x t : ℝ) :
    expEpigraphBarrier (x, t) = epigraphLogBarrier (fun y : ℝ ↦ -Real.log y) (t, -x) := by
  rfl

/-- The signed quarter-turn pulls the interior of the positive-ray negative-logarithm
epigraph back to the interior of the exponential epigraph in the Hilbert product. -/
private theorem preimage_negLogEpigraph_eq_expEpigraph :
    expEpigraphAffine ⁻¹'
        ((WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) ⁻¹'
          interior (constrainedEpigraph (Set.Ioi (0 : ℝ))
            (fun y : ℝ ↦ ((-Real.log y : ℝ) : WithTop ℝ)))) =
      (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) ⁻¹' interior expEpigraph := by
  ext z
  change (expEpigraphAffine z).ofLp ∈ interior _ ↔ z.ofLp ∈ interior expEpigraph
  rw [expEpigraphAffine_apply, mem_interior_constrainedEpigraph_negLog_iff,
    mem_interior_expEpigraph_iff]
  constructor
  · rintro ⟨ht, hx⟩
    have hxt : z.ofLp.1 < Real.log z.ofLp.2 := by linarith
    exact (Real.lt_log_iff_exp_lt ht).mp hxt
  · intro h
    have ht : 0 < z.ofLp.2 := lt_trans (Real.exp_pos z.ofLp.1) h
    have hxt : z.ofLp.1 < Real.log z.ofLp.2 := (Real.lt_log_iff_exp_lt ht).mpr h
    exact ⟨ht, by linarith⟩

/-- The function `(x, t) ↦ -log t - log (log t - x)` is a `2`-self-concordant
barrier on the interior of the exponential epigraph, viewed on the Hilbert product
`WithLp 2 (ℝ × ℝ)` through `WithLp.ofLp`. -/
theorem expEpigraphBarrier_isSelfConcordantBarrierOnWith :
    IsSelfConcordantBarrierOnWith
      ((WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) ⁻¹' interior expEpigraph)
      (2 : NNReal)
      (fun z : WithLp 2 (ℝ × ℝ) ↦ expEpigraphBarrier z.ofLp) := by
  have hpullback :=
    epigraphLogBarrier_negLog_isSelfConcordantBarrierOnWith.comp_continuousAffineMap
      expEpigraphAffine
  rw [preimage_negLogEpigraph_eq_expEpigraph] at hpullback
  have hobjective :
      (epigraphLogBarrier (fun y : ℝ ↦ -Real.log y) ∘ WithLp.ofLp) ∘ expEpigraphAffine =
        (fun z : WithLp 2 (ℝ × ℝ) ↦ expEpigraphBarrier z.ofLp) := by
    funext z
    simp only [Function.comp_def, expEpigraphAffine_apply]
    exact (expEpigraphBarrier_eq_negLog_pullback z.ofLp.1 z.ofLp.2).symm
  rwa [← hobjective]

end ConvexAnalysis
