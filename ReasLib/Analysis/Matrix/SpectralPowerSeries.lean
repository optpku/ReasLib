/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars

/-!
# Power series for symmetric spectral functions

A real power series with positive radius of convergence and nonnegative
coefficients from degree two onward defines a function on the open interval
of convergence. It also defines a function on real symmetric matrices whose
eigenvalues lie in that interval, by summing the scalar function over the
eigenvalues with multiplicity. On this domain the matrix function is the sum
of the series whose terms are the scalar coefficients times the traces of
the corresponding matrix powers.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 6.
-/

@[expose] public section

open Matrix
open scoped BigOperators RealSymmetricMatrixSpace

noncomputable section

/-- An analytic symmetric spectral function is given by a real power series
`f(τ) = a_0 + ∑_{k=1}^∞ a_k τ^k` whose genuine radius of convergence is positive and whose
coefficients are nonnegative for every degree `k ≥ 2`. It induces a scalar function on the open
interval of convergence and, for each `n`, a spectral function on the symmetric matrices whose
eigenvalues lie in that interval. -/
def AnalyticSymmetricSpectralFunction :=
  {coeff : ℕ → ℝ //
    0 < (FormalMultilinearSeries.ofScalars ℝ coeff).radius ∧
      ∀ k : ℕ, 2 ≤ k → 0 ≤ coeff k}

namespace AnalyticSymmetricSpectralFunction

/-- Construct an analytic symmetric spectral function from real coefficients with positive
convergence radius and nonnegative coefficients in degrees at least two. -/
def mk (coeff : ℕ → ℝ)
    (has_pos_radius : 0 < (FormalMultilinearSeries.ofScalars ℝ coeff).radius)
    (coeff_nonneg : ∀ k : ℕ, 2 ≤ k → 0 ≤ coeff k) : AnalyticSymmetricSpectralFunction :=
  ⟨coeff, has_pos_radius, coeff_nonneg⟩

variable (Φ : AnalyticSymmetricSpectralFunction)

/-- The coefficients of the scalar power series defining `Φ`. -/
abbrev coeff : ℕ → ℝ :=
  (show {_a : ℕ → ℝ // _} from Φ).val

/-- The scalar power series defining `Φ` has positive convergence radius. -/
theorem has_pos_radius : 0 < (FormalMultilinearSeries.ofScalars ℝ Φ.coeff).radius :=
  (show {_a : ℕ → ℝ // _} from Φ).property.1

/-- The coefficient of degree `k` in `Φ` is nonnegative when `2 ≤ k`. -/
theorem coeff_nonneg (k : ℕ) (hk : 2 ≤ k) : 0 ≤ Φ.coeff k :=
  (show {_a : ℕ → ℝ // _} from Φ).property.2 k hk

/-- The genuine radius of convergence of `Φ`. -/
abbrev radius : ENNReal :=
  (FormalMultilinearSeries.ofScalars ℝ Φ.coeff).radius

/-- The scalar convergence domain `(-Φ.radius, Φ.radius)`, written in the canonical `eball`
language used by mathlib's scalar-series API. -/
def scalarDom : Set ℝ :=
  Metric.eball (0 : ℝ) Φ.radius

/-- The scalar function induced by `Φ` is the canonical sum of its scalar formal power series. -/
def scalarFun : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum Φ.coeff

/-- The induced matrix spectral domain: every eigenvalue lies in the scalar convergence domain. -/
def dom {n : ℕ} : Set (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  {X | ∀ i : Fin n,
    (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i ∈
      Φ.scalarDom}

/-- The spectral function induced by `Φ`. It sums the canonical scalar-series evaluations
over the eigenvalues of the matrix. The domain of convergence is `Φ.dom`. -/
def matrixFun {n : ℕ} (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  ∑ i : Fin n, Φ.scalarFun
    ((RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i)

/-- The canonical radius of convergence attached to `Φ` is strictly positive. -/
theorem radius_pos : 0 < Φ.radius :=
  Φ.has_pos_radius

/-- The scalar function of `Φ` is represented by its canonical scalar formal power series on the
open ball of radius `Φ.radius`. -/
theorem hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall
      (FormalMultilinearSeries.ofScalarsSum Φ.coeff)
      (FormalMultilinearSeries.ofScalars ℝ Φ.coeff)
      0
      Φ.radius :=
  (FormalMultilinearSeries.ofScalars ℝ Φ.coeff).hasFPowerSeriesOnBall Φ.radius_pos

/-- The scalar function attached to `Φ` has the expected convergent power-series expansion at every
point of the scalar domain. -/
theorem scalar_hasSum {τ : ℝ} (hτ : τ ∈ Φ.scalarDom) :
    HasSum (fun k : ℕ ↦ Φ.coeff k * τ ^ k) (Φ.scalarFun τ) := by
  simpa only [scalarFun, FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using!
    FormalMultilinearSeries.hasSum (FormalMultilinearSeries.ofScalars ℝ Φ.coeff) hτ

/-- A symmetric matrix is in the matrix convergence domain exactly when every eigenvalue is
in the scalar convergence domain. -/
@[simp] theorem mem_dom_iff {n : ℕ}
    {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)} :
    X ∈ Φ.dom ↔ ∀ i : Fin n,
      (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i ∈
        Φ.scalarDom :=
  Iff.rfl

/-- The matrix spectral value is the finite sum of the canonical scalar-series sums evaluated
at the matrix eigenvalues. -/
@[simp] theorem matrixFun_apply {n : ℕ}
    {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)} :
    Φ.matrixFun X = ∑ i : Fin n, FormalMultilinearSeries.ofScalarsSum Φ.coeff
      ((RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i) :=
  rfl

/-- Summing the scalar power-series expansions over the finitely many
eigenvalues of `X` produces the matrix spectral value `Φ.matrixFun X`. -/
private theorem matrixFun_hasSum_eigenvaluePowers
    {n : ℕ} {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)} (hX : X ∈ Φ.dom) :
    HasSum
      (fun k : ℕ ↦ ∑ i : Fin n, Φ.coeff k *
        ((RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i) ^ k)
      (Φ.matrixFun X) := by
  let eigenvalues :=
    (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues
  have hscalar :
      ∀ i : Fin n, HasSum (fun k : ℕ ↦ Φ.coeff k * eigenvalues i ^ k)
        (Φ.scalarFun (eigenvalues i)) :=
    fun i ↦ Φ.scalar_hasSum (hX i)
  -- Assemble the scalar series over the finite eigenvalue index set by induction on the finset.
  have hpartial :
      ∀ s : Finset (Fin n),
        HasSum
          (fun k : ℕ ↦ s.sum (fun i ↦ Φ.coeff k * eigenvalues i ^ k))
          (s.sum fun i ↦ Φ.scalarFun (eigenvalues i)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro i s hi hs
      -- Add the scalar expansion for the new eigenvalue to the already assembled partial sum.
      have hiSeries := hscalar i
      have hsum := hiSeries.add hs
      simpa [Finset.sum_insert, hi, add_comm, add_left_comm, add_assoc] using hsum
  -- The full finite sum over `Fin n` is exactly `Φ.matrixFun X`.
  exact hpartial Finset.univ

/-- On the matrix convergence domain, the matrix spectral value is the sum of the series
whose term in degree `k` is the scalar coefficient times the trace of the `k`-th matrix power. -/
theorem matrixFun_hasSum_powerTrace {n : ℕ}
    {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)} (hX : X ∈ Φ.dom) :
    HasSum (fun k : ℕ ↦ Φ.coeff k * π[k] X) (Φ.matrixFun X) := by
  have hseries := Φ.matrixFun_hasSum_eigenvaluePowers hX
  have hHermitian :=
    (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real
  have htrace (k : ℕ) : π[k] X = ∑ i : Fin n, (hHermitian.eigenvalues i) ^ k := by
    rw [RealSymmetricMatrixSpace.powerTrace_def]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hHermitian.trace_pow_eq_sum_eigenvalue_pow k
  simpa only [htrace, Finset.mul_sum] using hseries

end AnalyticSymmetricSpectralFunction
