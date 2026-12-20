/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.TraceExp
public import ReasLib.Analysis.Matrix.OperatorNorm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import ReasLib.Analysis.Calculus.LineDeriv.Iterated
import ReasLib.Analysis.Matrix.PowerTrace
import ReasLib.Analysis.Matrix.PosSemidefPowerTrace
import ReasLib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Tactic

/-! # Second derivatives of diagonal trace-exponential slices -/

public section

noncomputable section

open NormedSpace
open scoped BigOperators RealSymmetricMatrixSpace RightActions

namespace Matrix

variable {n : ℕ}

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The ambient diagonal affine slice
`t ↦ Trace (exp (diagonal eig + t • K))` is `C²` at `0`. -/
private theorem contDiffAt_two_trace_exp_diagonal_line
    (eig : Fin n → ℝ) (K : (Matrix (Fin n) (Fin n) ℝ)) :
    ContDiffAt ℝ 2
      (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal eig + t • K)))
      0 := by
  have hline : ContDiff ℝ 2 (fun t : ℝ ↦ Matrix.diagonal eig + t • K) := by
    -- The diagonal slice is an affine line in the ambient matrix space.
    fun_prop
  simpa [Function.comp_def] using
    ((Matrix.contDiff_two_trace_exp (ι := Fin n)).comp hline).contDiffAt

private theorem powerTraceSliceSecondDeriv (m : ℕ) (X H : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) :
    iteratedDeriv 2 (fun t : ℝ ↦ π[m + 2] (X + t • H)) 0 =
      (m + 2 : ℝ) * (Finset.range (m + 1)).sum fun p ↦
        Matrix.trace (((((X ^ p : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) : (Matrix (Fin n) (Fin n) ℝ)) * (H : (Matrix (Fin n) (Fin n) ℝ)) *
          ((X ^ (m + 2 - 2 - p) : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) : (Matrix (Fin n) (Fin n) ℝ)))ᵀ) * (H : (Matrix (Fin n) (Fin n) ℝ))) := by
  have hk : 1 ≤ m + 2 := by omega
  have hslice := secondDirectionalDerivative_eq_iteratedFDeriv
    (x := X) (u := H) (RealSymmetricMatrixSpace.powerTrace_contDiff (m + 2) hk).contDiffAt
  have hsum :=
    RealSymmetricMatrixSpace.powerTrace_iteratedFDeriv_two_eq_frobenius_sum (m + 2) hk X H
  have hrange : m + 2 - 1 = m + 1 := by omega
  exact hslice.trans (by simpa only [hrange, Nat.cast_add, Nat.cast_ofNat] using! hsum)

/-- Adding a scalar to every diagonal entry is the same as adding a
scalar multiple of the identity matrix. -/
private theorem diagonal_add_const_eq_add_smul_one
    {n : ℕ} (eig : Fin n → ℝ) (c : ℝ) :
    Matrix.diagonal (fun i ↦ eig i + c) =
      Matrix.diagonal eig + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  -- Compare both matrices entrywise on and off the diagonal.
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hij]

/-- Shifting the diagonal slice by a scalar factor multiplies the
trace exponential by `exp c`. -/
private theorem traceExpDiagonalShift_eq_exp_mul_traceExp
    {n : ℕ} (eig : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (c t : ℝ) :
    Matrix.trace (exp (Matrix.diagonal (fun i ↦ eig i + c) + t • K)) =
      Real.exp c * Matrix.trace (exp (Matrix.diagonal eig + t • K)) := by
  have hrewrite :
      Matrix.diagonal (fun i ↦ eig i + c) + t • K =
        (Matrix.diagonal eig + t • K) + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [diagonal_add_const_eq_add_smul_one]
    simp [add_assoc, add_comm]
  have hscalarOne :
      c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ : Fin n ↦ c) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have hcomm :
      Commute (Matrix.diagonal eig + t • K) (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [hscalarOne]
    simpa using
      (Matrix.scalar_commute
        (n := Fin n)
        c
        (Commute.all c)
        (Matrix.diagonal eig + t • K)).symm
  have hexpScalar :
      exp (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        Real.exp c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    calc
      exp (c • (1 : Matrix (Fin n) (Fin n) ℝ))
          = exp (Matrix.diagonal (fun _ : Fin n ↦ c)) := by
              rw [hscalarOne]
      _ = Matrix.diagonal (fun _ : Fin n ↦ exp c) := by
            rw [Matrix.exp_diagonal]
            congr
            funext i
            simp
      _ = Matrix.diagonal (fun _ : Fin n ↦ Real.exp c) := by
            simp [Real.exp_eq_exp_ℝ]
      _ = Real.exp c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
            ext i j
            by_cases hij : i = j
            · subst hij
              simp [Matrix.diagonal]
            · simp [Matrix.diagonal, hij]
  -- Commute the scalar identity shift through the matrix exponential and then factor out `exp c`.
  calc
    Matrix.trace (exp (Matrix.diagonal (fun i ↦ eig i + c) + t • K))
        =
          Matrix.trace
            (exp ((Matrix.diagonal eig + t • K) + c • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
            rw [hrewrite]
    _ =
        Matrix.trace
          (exp (Matrix.diagonal eig + t • K) * exp (c • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
          rw [Matrix.exp_add_of_commute _ _ hcomm]
    _ =
        Matrix.trace
          (exp (Matrix.diagonal eig + t • K) * (Real.exp c • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
          rw [hexpScalar]
    _ = Matrix.trace (Real.exp c • exp (Matrix.diagonal eig + t • K)) := by
          simp
    _ = Real.exp c * Matrix.trace (exp (Matrix.diagonal eig + t • K)) := by
          simp [Matrix.trace_smul, mul_comm]

/-- Shifting the exponential diagonal weights by a scalar factor
multiplies the weighted quadratic trace by `exp c`. -/
private theorem traceExpSquareWeight_shift_eq_exp_mul
    {n : ℕ} (eig : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i + c)) * K * K) =
      Real.exp c * Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) := by
  have hdiag :
      Matrix.diagonal (fun i ↦ Real.exp (eig i + c)) =
        Real.exp c • Matrix.diagonal (fun i ↦ Real.exp (eig i)) := by
    -- Pull the scalar `exp c` out of the diagonal matrix entrywise.
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, Real.exp_add, mul_comm]
    · simp [Matrix.diagonal, hij]
  calc
    Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i + c)) * K * K)
        = Matrix.trace ((Real.exp c • Matrix.diagonal (fun i ↦ Real.exp (eig i))) * K * K) := by
            rw [hdiag]
    _ = Matrix.trace (Real.exp c • (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K)) := by
          simp [Matrix.mul_assoc]
    _ = Real.exp c * Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) := by
          simp [Matrix.trace_smul]

/-- The trace of the affine-slice exponential splits into the
constant term, the affine term, and the degree-`m + 2` exponential tail. -/
private theorem traceExpAffineSlice_eq_traceOne_add_traceLine_add_tsumTail
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix.trace (exp (A + t • B)) =
      Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) +
        Matrix.trace (A + t • B) +
        ∑' m : ℕ,
          Matrix.trace ((A + t • B) ^ (m + 2)) / ((Nat.factorial (m + 2)) : ℝ) := by
  let X : Matrix (Fin n) (Fin n) ℝ := A + t • B
  let a : ℕ → ℝ := fun m ↦ Matrix.trace (X ^ (m + 1)) / ((Nat.factorial (m + 1)) : ℝ)
  have hsummable :
      Summable a := by
    have hsum :
        Summable
          (fun m : ℕ ↦ Matrix.trace ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • X ^ m)) := by
      -- The ambient exponential series stays summable after applying the continuous trace map.
      simpa [traceCLM_apply] using
        (expSeries_summable' (𝕂 := ℝ) X).mapL (traceCLM (ι := Fin n))
    -- Dropping the constant term leaves the shifted exponential trace series.
    simpa [a, Function.comp_def, div_eq_mul_inv, Matrix.trace_smul, mul_comm,
      mul_left_comm, mul_assoc] using! hsum.comp_injective Nat.succ_injective
  have hsplit :
      ∑' m : ℕ, a m = a 0 + ∑' m : ℕ, a (m + 1) := by
    simpa using (hsummable.sum_add_tsum_nat_add 1).symm
  -- Split the `Trace 1 + tsum` series into the affine term and the degree-`m + 2`
  -- tail needed later.
  calc
    Matrix.trace (exp (A + t • B))
        = Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) + ∑' m : ℕ, a m := by
            simpa [X, a] using trace_exp_eq_trace_one_add_tsum (ι := Fin n) A B t
    _ = Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) + (a 0 + ∑' m : ℕ, a (m + 1)) := by
          rw [hsplit]
    _ = Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) +
          Matrix.trace (A + t • B) +
          ∑' m : ℕ, Matrix.trace ((A + t • B) ^ (m + 2)) / ((Nat.factorial (m + 2)) : ℝ) := by
            simp [X, a, add_assoc]

/-- The degree-`m + 2` tail coefficient has second derivative equal
to the exact mixed-trace sum supplied by the power-trace formula. -/
private theorem powerTraceTailCoeff_iteratedDerivTwo_eq_mixedTraceSum
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) (m : ℕ) :
    iteratedDeriv 2
        (fun t : ℝ ↦
          Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
            ((Nat.factorial (m + 2)) : ℝ)) 0 =
      ((((Nat.factorial (m + 1)) : ℝ)⁻¹) *
        (Finset.sum (Finset.range (m + 1)) fun p ↦
          Matrix.trace
            ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K))) := by
  let Xs : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨Matrix.diagonal lam, by
      rw [RealSymmetricMatrixSpace.mem_iff_isSymm]
      exact Matrix.isSymm_diagonal _⟩
  let Hs : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨K, by
      rw [RealSymmetricMatrixSpace.mem_iff_isSymm, Matrix.IsSymm]
      exact hK⟩
  let c : ℝ := (((Nat.factorial (m + 2)) : ℕ) : ℝ)⁻¹
  have hpower :
      iteratedDeriv 2 (fun s : ℝ ↦ π[m + 2] (Xs + s • Hs)) 0 =
        (m + 2 : ℝ) *
          Finset.sum (Finset.range (m + 1)) (fun p ↦
            Matrix.trace
              ((Matrix.diagonal lam) ^ (m - p) * (K * ((Matrix.diagonal lam) ^ p * K)))) := by
    simpa [Xs, Hs, Matrix.transpose_mul, Matrix.mul_assoc, hK] using
      powerTraceSliceSecondDeriv m Xs Hs
  have hterm :
      ∀ p : ℕ,
        Matrix.trace ((Matrix.diagonal lam) ^ (m - p) * (K * ((Matrix.diagonal lam) ^ p * K))) =
          Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K) := by
    intro p
    -- Cyclicity of trace swaps the two diagonal-power/K blocks.
    have hswap :=
      Matrix.trace_mul_comm
        ((Matrix.diagonal lam) ^ (m - p) * K)
        ((Matrix.diagonal lam) ^ p * K)
    simpa [Matrix.mul_assoc] using hswap
  have hcoeff :
      c * (m + 2 : ℝ) = (((Nat.factorial (m + 1)) : ℝ)⁻¹) := by
    -- Normalize the factorial coefficient after the power-trace formula contributes the factor `m + 2`.
    have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
    have hfac :
        ((Nat.factorial (m + 2)) : ℝ) =
          (m + 2 : ℝ) * ((Nat.factorial (m + 1)) : ℝ) := by
      exact_mod_cast (Nat.factorial_succ (m + 1))
    calc
      c * (m + 2 : ℝ) = ((Nat.factorial (m + 2) : ℝ)⁻¹) * (m + 2 : ℝ) := by rfl
      _ = ((((m + 2 : ℝ) * ((Nat.factorial (m + 1)) : ℝ)))⁻¹) * (m + 2 : ℝ) := by rw [hfac]
      _ = (((Nat.factorial (m + 1)) : ℝ)⁻¹) := by
            field_simp [hm2]
  -- Rewrite the scalar slice through the power-trace formula and simplify the symmetric trace term.
  calc
    iteratedDeriv 2
        (fun t : ℝ ↦
          Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
            ((Nat.factorial (m + 2)) : ℝ)) 0
      = iteratedDeriv 2 (fun t : ℝ ↦ c * π[m + 2] (Xs + t • Hs)) 0 := by
          congr 1
          funext t
          simp [c, Xs, Hs, RealSymmetricMatrixSpace.powerTrace_def,
            div_eq_mul_inv, mul_comm]
    _ = c * iteratedDeriv 2 (fun t : ℝ ↦ π[m + 2] (Xs + t • Hs)) 0 := by
          rw [iteratedDeriv_const_mul_field]
    _ = c * ((m + 2 : ℝ) *
          Finset.sum (Finset.range (m + 1)) (fun p ↦
            Matrix.trace
              ((Matrix.diagonal lam) ^ (m - p) * (K * ((Matrix.diagonal lam) ^ p * K))))) := by
          rw [hpower]
    _ = c * ((m + 2 : ℝ) *
          Finset.sum (Finset.range (m + 1)) (fun p ↦
            Matrix.trace
              ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K))) := by
          congr 2
          refine Finset.sum_congr rfl ?_
          intro p hp
          exact hterm p
    _ = (((Nat.factorial (m + 1)) : ℝ)⁻¹) *
          (Finset.sum (Finset.range (m + 1)) fun p ↦
            Matrix.trace
              ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K)) := by
          calc
            c * ((m + 2 : ℝ) *
                Finset.sum (Finset.range (m + 1)) (fun p ↦
                  Matrix.trace
                    ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K)))
              = (c * (m + 2 : ℝ)) *
                  Finset.sum (Finset.range (m + 1)) (fun p ↦
                    Matrix.trace
                      ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K)) := by
                        ring
            _ = (((Nat.factorial (m + 1)) : ℝ)⁻¹) *
                  Finset.sum (Finset.range (m + 1)) (fun p ↦
                    Matrix.trace
                      ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K)) := by
                        rw [hcoeff]

/-- The diagonal affine slice stays symmetric when the direction is
symmetric. -/
private theorem diagonalAffineSlice_transpose_eq_self
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) (t : ℝ) :
    Matrix.transpose (Matrix.diagonal lam + t • K) = Matrix.diagonal lam + t • K := by
  -- The diagonal term is symmetric, and the direction keeps that symmetry after scalar scaling.
  simp [Matrix.transpose_add, hK]

/-- Every within-iterated derivative of a tail coefficient is
ordinary differentiable at interior points of `(-1, 1)`. -/
private theorem differentiableAt_iteratedDerivWithin_traceExpTailCoeff
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (m a : ℕ) {t : ℝ} (_ha : a ≤ 2) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ
      (iteratedDerivWithin a
        (fun s : ℝ ↦
          Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2)) /
            ((Nat.factorial (m + 2)) : ℝ))
        (Set.Ioo (-1 : ℝ) 1))
      t := by
  let f : ℝ → ℝ := fun s : ℝ ↦
    Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2)) /
      ((Nat.factorial (m + 2)) : ℝ)
  have hcont : ContDiff ℝ ⊤ f := by
    have htrace : ContDiff ℝ ⊤ (fun M : (Matrix (Fin n) (Fin n) ℝ) ↦ Matrix.trace M) := by
      -- The bundled ambient trace map is smooth of all orders on the Frobenius owner.
      exact (traceCLM (ι := Fin n)).contDiff
    have hline : ContDiff ℝ ⊤ (fun s : ℝ ↦ Matrix.diagonal lam + s • K) := by
      -- The coefficient slice is an affine line in ambient matrix space.
      fun_prop
    have hpow : ContDiff ℝ ⊤ (fun M : (Matrix (Fin n) (Fin n) ℝ) ↦ M ^ (m + 2)) := by
      -- Matrix powers are polynomial, hence smooth of all orders.
      fun_prop
    have htracePow : ContDiff ℝ ⊤
        (fun s : ℝ ↦ Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2))) := by
      -- First compose the affine slice with the power map, then evaluate the trace.
      simpa [Function.comp_def] using htrace.comp (hpow.comp hline)
    have hconst : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (((Nat.factorial (m + 2)) : ℝ)⁻¹)) :=
      contDiff_const
    simpa [f, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (hconst.mul htracePow)
  have hcontOn : ContDiffOn ℝ ⊤ f (Set.Ioo (-1 : ℝ) 1) := hcont.contDiffOn
  have hdiffWithin :
      DifferentiableWithinAt ℝ
        (iteratedDerivWithin a f (Set.Ioo (-1 : ℝ) 1))
        (Set.Ioo (-1 : ℝ) 1) t := by
    -- On the open interval, smooth coefficient slices have differentiable iterated derivatives.
    exact
      hcontOn t ht |>.differentiableWithinAt_iteratedDerivWithin
        (by simp)
        (by simpa [Set.insert_eq_of_mem ht] using uniqueDiffOn_Ioo (-1 : ℝ) 1)
  -- Interior differentiability upgrades the within-derivative to an ordinary derivative.
  exact hdiffWithin.differentiableAt (isOpen_Ioo.mem_nhds ht)

/-- The first within-derivatives of the degree-`m + 2` tail
coefficients are summable locally uniformly on `(-1, 1)`. -/
private theorem summableLocallyUniformlyOn_iteratedDerivWithin_one_traceExpTailCoeff
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    SummableLocallyUniformlyOn
      (fun m : ℕ ↦
        iteratedDerivWithin 1
          (fun t : ℝ ↦
            Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
              ((Nat.factorial (m + 2)) : ℝ))
          (Set.Ioo (-1 : ℝ) 1))
      (Set.Ioo (-1 : ℝ) 1) := by
  rcases
      exists_trace_exp_majorant (ι := Fin n) (A := Matrix.diagonal lam) (B := K) with
    ⟨u, hu, hu_bound⟩
  let v : ℕ → ℝ := fun m ↦ u (m + 1)
  -- Package the global affine-slice derivative majorant as a locally uniform bound on every
  -- compact subset of `(-1, 1)`.
  refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_Ioo ?_
  intro Kc hKc hKc_compact
  refine ⟨v, ?_, ?_⟩
  · -- Shifting the summable majorant by one index keeps it summable.
    exact hu.comp_injective Nat.succ_injective
  · intro m t ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := hKc ht
    have hderiv :
        iteratedDerivWithin 1
            (fun s : ℝ ↦
              Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2)) /
                ((Nat.factorial (m + 2)) : ℝ))
            (Set.Ioo (-1 : ℝ) 1) t =
          Matrix.trace (K * (Matrix.diagonal lam + t • K) ^ (m + 1)) /
            ((Nat.factorial (m + 1)) : ℝ) := by
      -- On the open interval, the first within-derivative is the ordinary derivative supplied by
      -- the affine-slice power-term differentiation lemma.
      rw [iteratedDerivWithin_one]
      exact
        (hasDerivAt_trace_exp_term
          (ι := Fin n) (A := Matrix.diagonal lam) (B := K) (m := m + 1) t
        ).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ioo (-1 : ℝ) 1).uniqueDiffWithinAt ht')
    calc
      ‖iteratedDerivWithin 1
          (fun s : ℝ ↦
            Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2)) /
              ((Nat.factorial (m + 2)) : ℝ))
          (Set.Ioo (-1 : ℝ) 1) t‖
        =
          ‖Matrix.trace (K * (Matrix.diagonal lam + t • K) ^ (m + 1)) /
            ((Nat.factorial (m + 1)) : ℝ)‖ := by
              rw [hderiv]
      _ ≤ u (m + 1) := hu_bound (m + 1) t ht'
      _ = v m := rfl

/-- Each tail coefficient is `C²` along the diagonal affine slice. -/
private theorem traceExpTailCoeff_contDiffAtTwo
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (t : ℝ) :
    ContDiffAt ℝ 2
      (fun s : ℝ ↦
        Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2)) /
          ((Nat.factorial (m + 2)) : ℝ))
      t := by
  let f : ℝ → ℝ := fun s : ℝ ↦
    Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2)) /
      ((Nat.factorial (m + 2)) : ℝ)
  have hcont : ContDiff ℝ ⊤ f := by
    have htrace : ContDiff ℝ ⊤ (fun M : (Matrix (Fin n) (Fin n) ℝ) ↦ Matrix.trace M) := by
      -- The bundled trace map is smooth on the ambient Frobenius matrix surface.
      exact (traceCLM (ι := Fin n)).contDiff
    have hline : ContDiff ℝ ⊤ (fun s : ℝ ↦ Matrix.diagonal lam + s • K) := by
      -- The coefficient slice is an affine line in the ambient matrix algebra.
      fun_prop
    have hpow : ContDiff ℝ ⊤ (fun M : (Matrix (Fin n) (Fin n) ℝ) ↦ M ^ (m + 2)) := by
      -- Matrix powers are polynomial, so they are smooth of all orders.
      fun_prop
    have htracePow : ContDiff ℝ ⊤
        (fun s : ℝ ↦ Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2))) := by
      -- Compose the affine slice with the power map before applying trace.
      simpa [Function.comp_def] using htrace.comp (hpow.comp hline)
    have hconst : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (((Nat.factorial (m + 2)) : ℝ)⁻¹)) :=
      contDiff_const
    simpa [f, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (hconst.mul htracePow)
  exact (hcont.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt

/-- The degree-`m + 2` exponential tail coefficients form a
pointwise summable series. -/
private theorem summable_traceExpTailCoeff
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Summable
      (fun m : ℕ ↦
        Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
          ((Nat.factorial (m + 2)) : ℝ)) := by
  let X : (Matrix (Fin n) (Fin n) ℝ) := Matrix.diagonal lam + t • K
  have hsum :
      Summable
        (fun m : ℕ ↦ Matrix.trace ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • X ^ m)) := by
    -- The ambient exponential series stays summable after applying the continuous trace map.
    simpa [traceCLM_apply] using
      (expSeries_summable' (𝕂 := ℝ) X).mapL (traceCLM (ι := Fin n))
  have hshift : Function.Injective (fun m : ℕ ↦ m + 2) := by
    intro a b hab
    exact Nat.succ.inj <| Nat.succ.inj hab
  -- The tail series is the doubly shifted exponential trace series.
  simpa [X, Function.comp_def, div_eq_mul_inv, Matrix.trace_smul, mul_comm,
    mul_left_comm, mul_assoc] using! hsum.comp_injective hshift

/-- At interior points of `(-1, 1)`, the second within-derivative
of a tail coefficient matches the the power-trace formula Frobenius insertion sum at the translated
base point. -/
private theorem iteratedDerivWithin_two_traceExpTailCoeff_eq_frobeniusSum
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    iteratedDerivWithin 2
        (fun s : ℝ ↦
          Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2)) /
            ((Nat.factorial (m + 2)) : ℝ))
        (Set.Ioo (-1 : ℝ) 1) t =
      ((((Nat.factorial (m + 1)) : ℝ)⁻¹) *
        (Finset.sum (Finset.range (m + 1)) fun p ↦
          Matrix.trace
            ((((Matrix.diagonal lam + t • K) ^ p * K *
                (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K))) := by
  let f : ℝ → ℝ := fun s : ℝ ↦
    Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2)) /
      ((Nat.factorial (m + 2)) : ℝ)
  let Xs : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨Matrix.diagonal lam + t • K, by
      rw [RealSymmetricMatrixSpace.mem_iff_isSymm, Matrix.IsSymm]
      exact diagonalAffineSlice_transpose_eq_self lam K hK t⟩
  let Hs : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨K, by
      rw [RealSymmetricMatrixSpace.mem_iff_isSymm, Matrix.IsSymm]
      exact hK⟩
  let c : ℝ := (((Nat.factorial (m + 2)) : ℕ) : ℝ)⁻¹
  have hwithin :
      iteratedDerivWithin 2 f (Set.Ioo (-1 : ℝ) 1) t = iteratedDeriv 2 f t := by
    -- Interior points of the open interval may be treated with the ordinary iterated derivative.
    exact
      iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Ioo (-1 : ℝ) 1)
        (traceExpTailCoeff_contDiffAtTwo lam K m t)
        ht
  have hshift :
      iteratedDeriv 2 f t = iteratedDeriv 2 (fun s : ℝ ↦ f (t + s)) 0 := by
    -- Shift the scalar variable so the second derivative is evaluated at the origin.
    have hshift' :
        iteratedDeriv 2 (fun s : ℝ ↦ f (t + s)) 0 = iteratedDeriv 2 f t := by
      simpa using congrArg (fun h : ℝ → ℝ ↦ h 0) (iteratedDeriv_comp_const_add 2 f t)
    exact hshift'.symm
  have hpower :
      iteratedDeriv 2 (fun s : ℝ ↦ π[m + 2] (Xs + s • Hs)) 0 =
        (m + 2 : ℝ) *
          Finset.sum (Finset.range (m + 1)) (fun p ↦
            Matrix.trace
              ((Matrix.diagonal lam + t • K) ^ (m - p) *
                (K * (((Matrix.diagonal lam + t • K) ^ p) * K)))) := by
    -- Rewrite the the power-trace formula Frobenius sum back to ambient matrix powers at the shifted
    -- diagonal base point.
    simpa [Xs, Hs, Matrix.transpose_mul, Matrix.mul_assoc, hK] using
      powerTraceSliceSecondDeriv m Xs Hs
  have hcoeff :
      c * (m + 2 : ℝ) = (((Nat.factorial (m + 1)) : ℝ)⁻¹) := by
    -- Normalize the factorial coefficient after the second derivative contributes `m + 2`.
    have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
    have hfac :
        ((Nat.factorial (m + 2)) : ℝ) =
          (m + 2 : ℝ) * ((Nat.factorial (m + 1)) : ℝ) := by
      exact_mod_cast (Nat.factorial_succ (m + 1))
    calc
      c * (m + 2 : ℝ) = ((Nat.factorial (m + 2) : ℝ)⁻¹) * (m + 2 : ℝ) := by rfl
      _ = ((((m + 2 : ℝ) * ((Nat.factorial (m + 1)) : ℝ)))⁻¹) * (m + 2 : ℝ) := by rw [hfac]
      _ = (((Nat.factorial (m + 1)) : ℝ)⁻¹) := by
            field_simp [hm2]
  have hsliceTerm :
      ∀ p : ℕ,
        Matrix.trace
            ((Matrix.diagonal lam + t • K) ^ (m - p) *
              (K * (((Matrix.diagonal lam + t • K) ^ p) * K))) =
          Matrix.trace
            ((((Matrix.diagonal lam + t • K) ^ p * K *
                (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K) := by
    intro p
    have hA :
        Matrix.transpose (Matrix.diagonal lam + t • K) =
          Matrix.diagonal lam + t • K :=
      diagonalAffineSlice_transpose_eq_self lam K hK t
    simp [Matrix.transpose_mul, Matrix.mul_assoc, hA, hK]
  calc
    iteratedDerivWithin 2 f (Set.Ioo (-1 : ℝ) 1) t = iteratedDeriv 2 f t := hwithin
    _ = iteratedDeriv 2 (fun s : ℝ ↦ f (t + s)) 0 := hshift
    _ = iteratedDeriv 2 (fun s : ℝ ↦ c * π[m + 2] (Xs + s • Hs)) 0 := by
          congr 1
          funext s
          simp [f, c, Xs, Hs, RealSymmetricMatrixSpace.powerTrace_def,
            div_eq_mul_inv, add_smul, add_assoc, add_left_comm, add_comm,
            mul_comm]
    _ = c * iteratedDeriv 2 (fun s : ℝ ↦ π[m + 2] (Xs + s • Hs)) 0 := by
          rw [iteratedDeriv_const_mul_field]
    _ =
        c * ((m + 2 : ℝ) *
          Finset.sum (Finset.range (m + 1)) (fun p ↦
            Matrix.trace
              ((Matrix.diagonal lam + t • K) ^ (m - p) *
                (K * (((Matrix.diagonal lam + t • K) ^ p) * K))))) := by
          rw [hpower]
    _ =
        c * ((m + 2 : ℝ) *
          Finset.sum (Finset.range (m + 1)) (fun p ↦
            Matrix.trace
              ((((Matrix.diagonal lam + t • K) ^ p * K *
                  (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K))) := by
          congr 2
          refine Finset.sum_congr rfl ?_
          intro p hp
          exact hsliceTerm p
    _ =
        (((Nat.factorial (m + 1)) : ℝ)⁻¹) *
          (Finset.sum (Finset.range (m + 1)) fun p ↦
            Matrix.trace
              ((((Matrix.diagonal lam + t • K) ^ p * K *
                  (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K)) := by
          calc
            c * ((m + 2 : ℝ) *
                Finset.sum (Finset.range (m + 1)) (fun p ↦
                  Matrix.trace
                    ((((Matrix.diagonal lam + t • K) ^ p * K *
                        (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K)))
              = (c * (m + 2 : ℝ)) *
                  Finset.sum (Finset.range (m + 1)) (fun p ↦
                    Matrix.trace
                      ((((Matrix.diagonal lam + t • K) ^ p * K *
                          (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K)) := by
                        ring
            _ = (((Nat.factorial (m + 1)) : ℝ)⁻¹) *
                  Finset.sum (Finset.range (m + 1)) (fun p ↦
                    Matrix.trace
                      ((((Matrix.diagonal lam + t • K) ^ p * K *
                          (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K)) := by
                        rw [hcoeff]

/-- The second within-derivatives of the degree-`m + 2` tail
coefficients are summable locally uniformly on `(-1, 1)`. -/
private theorem summableLocallyUniformlyOn_iteratedDerivWithin_two_traceExpTailCoeff
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) :
    SummableLocallyUniformlyOn
      (fun m : ℕ ↦
        iteratedDerivWithin 2
          (fun t : ℝ ↦
            Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
              ((Nat.factorial (m + 2)) : ℝ))
          (Set.Ioo (-1 : ℝ) 1))
      (Set.Ioo (-1 : ℝ) 1) := by
  let traceNorm := ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℝ) (traceCLM (ι := Fin n))
  have htrace_nonneg : 0 ≤ traceNorm := ContinuousLinearMap.opNorm_nonneg (σ₁₂ := RingHom.id ℝ) (traceCLM (ι := Fin n))
  let C : ℝ :=
    traceNorm * ‖K‖ * ‖K‖ * ‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * ‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖
  let R : ℝ := ‖Matrix.diagonal lam‖ + ‖K‖
  let v : ℕ → ℝ := fun m ↦ C * (R ^ m / ((Nat.factorial m) : ℝ))
  -- Package the global factorial-decaying majorant as a locally uniform order-2 estimate.
  refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_Ioo ?_
  intro Kc hKc hKc_compact
  refine ⟨v, ?_, ?_⟩
  · -- The majorant is a scalar multiple of the exponential series.
    have hpow : Summable (fun m : ℕ ↦ R ^ m / ((Nat.factorial m) : ℝ)) :=
      Real.summable_pow_div_factorial R
    simpa [v, C, R, mul_assoc] using hpow.mul_left C
  · intro m t ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := hKc ht
    have ht_abs : |t| ≤ 1 := by
      exact (abs_lt.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩).le
    have hsmul_norm : ‖t • K‖ ≤ ‖K‖ := by
      rw [norm_smul]
      calc
        |t| * ‖K‖ ≤ 1 * ‖K‖ := by
          exact mul_le_mul_of_nonneg_right ht_abs (norm_nonneg _)
        _ = ‖K‖ := by ring
    have hline_norm : ‖Matrix.diagonal lam + t • K‖ ≤ R := by
      calc
        ‖Matrix.diagonal lam + t • K‖ ≤ ‖Matrix.diagonal lam‖ + ‖t • K‖ := norm_add_le _ _
        _ ≤ ‖Matrix.diagonal lam‖ + ‖K‖ := by gcongr
        _ = R := rfl
    have hR_nonneg : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hpow_bound :
        ∀ k : ℕ,
          ‖(Matrix.diagonal lam + t • K) ^ k‖ ≤ ‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ k := by
      intro k
      induction k with
      | zero =>
          simp
      | succ j ih =>
          calc
            ‖(Matrix.diagonal lam + t • K) ^ (j + 1)‖
                = ‖(Matrix.diagonal lam + t • K) ^ j * (Matrix.diagonal lam + t • K)‖ := by
                    rw [pow_succ]
            _ ≤ ‖(Matrix.diagonal lam + t • K) ^ j‖ * ‖Matrix.diagonal lam + t • K‖ := by
                  exact norm_mul_le _ _
            _ ≤ (‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ j) * ‖Matrix.diagonal lam + t • K‖ := by
                  exact mul_le_mul_of_nonneg_right ih (norm_nonneg _)
            _ ≤ (‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ j) * R := by
                  exact mul_le_mul_of_nonneg_left hline_norm
                    (mul_nonneg (norm_nonneg _) (pow_nonneg hR_nonneg _))
            _ = ‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ (j + 1) := by
                  rw [pow_succ]
                  ring
    have hterm_bound :
        ∀ p ∈ Finset.range (m + 1),
          ‖Matrix.trace
              ((((Matrix.diagonal lam + t • K) ^ p * K *
                  (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K)‖
            ≤ C * R ^ m := by
      intro p hp
      have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hpow_split : R ^ p * R ^ (m - p) = R ^ m := by
        simpa [Nat.add_sub_of_le hp_le] using (pow_add R p (m - p)).symm
      calc
        ‖Matrix.trace
            ((((Matrix.diagonal lam + t • K) ^ p * K *
                (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K)‖
          ≤ traceNorm *
              ‖(((Matrix.diagonal lam + t • K) ^ p * K *
                    (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K‖ := by
                exact
                  (ContinuousLinearMap.le_opNorm (σ₁₂ := RingHom.id ℝ)
                    (traceCLM (ι := Fin n))
                    ((((Matrix.diagonal lam + t • K) ^ p * K *
                        (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K))
        _ ≤ traceNorm *
              (‖((Matrix.diagonal lam + t • K) ^ p * K *
                    (Matrix.diagonal lam + t • K) ^ (m - p)).transpose‖ * ‖K‖) := by
                gcongr
                exact norm_mul_le _ _
        _ = traceNorm *
              (‖(Matrix.diagonal lam + t • K) ^ p * K *
                  (Matrix.diagonal lam + t • K) ^ (m - p)‖ * ‖K‖) := by
                have hnorm :
                    ‖((Matrix.diagonal lam + t • K) ^ p * K *
                        (Matrix.diagonal lam + t • K) ^ (m - p)).transpose‖ =
                      ‖(Matrix.diagonal lam + t • K) ^ p * K *
                        (Matrix.diagonal lam + t • K) ^ (m - p)‖ := by
                  simpa [frobeniusNormedRing] using
                    (Matrix.frobenius_norm_transpose
                      ((Matrix.diagonal lam + t • K) ^ p * K *
                        (Matrix.diagonal lam + t • K) ^ (m - p)))
                rw [hnorm]
        _ ≤ traceNorm *
              (((‖(Matrix.diagonal lam + t • K) ^ p‖ * ‖K‖) *
                  ‖(Matrix.diagonal lam + t • K) ^ (m - p)‖) * ‖K‖) := by
                gcongr
                calc
                  ‖(Matrix.diagonal lam + t • K) ^ p * K *
                      (Matrix.diagonal lam + t • K) ^ (m - p)‖
                    ≤ ‖(Matrix.diagonal lam + t • K) ^ p * K‖ *
                        ‖(Matrix.diagonal lam + t • K) ^ (m - p)‖ := norm_mul_le _ _
                  _ ≤ (‖(Matrix.diagonal lam + t • K) ^ p‖ * ‖K‖) *
                        ‖(Matrix.diagonal lam + t • K) ^ (m - p)‖ := by
                        gcongr
                        exact norm_mul_le _ _
        _ ≤ traceNorm *
              (((‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ p) * ‖K‖) *
                  (‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ (m - p)) * ‖K‖) := by
                have hpowp := hpow_bound p
                have hpowmp := hpow_bound (m - p)
                have hleft :
                    (‖(Matrix.diagonal lam + t • K) ^ p‖ * ‖K‖) ≤
                      ((‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ p) * ‖K‖) := by
                  exact mul_le_mul_of_nonneg_right hpowp (norm_nonneg _)
                have hmid :
                    ((‖(Matrix.diagonal lam + t • K) ^ p‖ * ‖K‖) *
                        ‖(Matrix.diagonal lam + t • K) ^ (m - p)‖) ≤
                      (((‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ p) * ‖K‖) *
                        (‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ (m - p))) := by
                  exact mul_le_mul hleft hpowmp (norm_nonneg _) <|
                    mul_nonneg
                      (mul_nonneg (norm_nonneg _) (pow_nonneg hR_nonneg _))
                      (norm_nonneg _)
                have hright :
                    (((‖(Matrix.diagonal lam + t • K) ^ p‖ * ‖K‖) *
                        ‖(Matrix.diagonal lam + t • K) ^ (m - p)‖) * ‖K‖) ≤
                      ((((‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ p) * ‖K‖) *
                        (‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * R ^ (m - p))) * ‖K‖) := by
                  exact mul_le_mul_of_nonneg_right hmid (norm_nonneg _)
                exact mul_le_mul_of_nonneg_left hright htrace_nonneg
        _ = traceNorm *
              (‖K‖ * ‖K‖ * ‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * ‖(1 : (Matrix (Fin n) (Fin n) ℝ))‖ * (R ^ p * R ^ (m - p))) := by
              ring
        _ = C * R ^ m := by
              rw [hpow_split]
              ring
    have hsum_bound :
        ‖Finset.sum (Finset.range (m + 1)) (fun p ↦
            Matrix.trace
              ((((Matrix.diagonal lam + t • K) ^ p * K *
                  (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K))‖
          ≤ (m + 1 : ℝ) * (C * R ^ m) := by
      calc
        ‖Finset.sum (Finset.range (m + 1)) (fun p ↦
            Matrix.trace
              ((((Matrix.diagonal lam + t • K) ^ p * K *
                  (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K))‖
          ≤ Finset.sum (Finset.range (m + 1)) (fun p ↦
              ‖Matrix.trace
                  ((((Matrix.diagonal lam + t • K) ^ p * K *
                      (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K)‖) := by
                exact norm_sum_le _ _
        _ ≤ Finset.sum (Finset.range (m + 1)) (fun _ : ℕ ↦ C * R ^ m) := by
              exact Finset.sum_le_sum fun p hp ↦ hterm_bound p hp
        _ = (m + 1 : ℝ) * (C * R ^ m) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hfactor_nonneg : 0 ≤ (((Nat.factorial (m + 1)) : ℝ)⁻¹) := by
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    have hfactorial_pos : 0 < ((Nat.factorial m) : ℝ) := by
      exact Nat.cast_pos.mpr (Nat.factorial_pos m)
    calc
      ‖iteratedDerivWithin 2
          (fun s : ℝ ↦
            Matrix.trace ((Matrix.diagonal lam + s • K) ^ (m + 2)) /
              ((Nat.factorial (m + 2)) : ℝ))
          (Set.Ioo (-1 : ℝ) 1) t‖
        =
          ‖(((Nat.factorial (m + 1)) : ℝ)⁻¹) *
            Finset.sum (Finset.range (m + 1)) (fun p ↦
              Matrix.trace
                ((((Matrix.diagonal lam + t • K) ^ p * K *
                    (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K))‖ := by
              rw [iteratedDerivWithin_two_traceExpTailCoeff_eq_frobeniusSum lam K hK m ht']
      _ = (((Nat.factorial (m + 1)) : ℝ)⁻¹) *
            ‖Finset.sum (Finset.range (m + 1)) (fun p ↦
                Matrix.trace
                  ((((Matrix.diagonal lam + t • K) ^ p * K *
                      (Matrix.diagonal lam + t • K) ^ (m - p)).transpose) * K))‖ := by
              rw [norm_mul, Real.norm_of_nonneg hfactor_nonneg]
      _ ≤ (((Nat.factorial (m + 1)) : ℝ)⁻¹) * ((m + 1 : ℝ) * (C * R ^ m)) := by
            exact mul_le_mul_of_nonneg_left hsum_bound hfactor_nonneg
      _ = C * (R ^ m / ((Nat.factorial m) : ℝ)) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp [hfactorial_pos.ne']
      _ = v m := by
            simp [v, C, R]

/-- The full range of mixed trace terms at total degree `m` is
bounded by `(m + 1)` copies of the pure diagonal power weight. -/
private theorem mixedTraceSum_le_diagonalPowerWeight
    [Nonempty (Fin n)] (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) (hlam : ∀ i : Fin n, 0 ≤ lam i) (m : ℕ) :
    (Finset.sum (Finset.range (m + 1)) fun p ↦
      Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K))
      ≤ (m + 1 : ℝ) * Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K) := by
  have hpointwise :
      ∀ p ∈ Finset.range (m + 1),
        Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K) ≤
          Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K) := by
    intro r hr
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsum_nat : r + (m - r) = m := Nat.add_sub_of_le hr_le
    have hdiagPow (k : ℕ) :
        Matrix.diagonal (lam ^ k) = Matrix.diagonal (fun i ↦ lam i ^ k) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    have hmixed :
        Matrix.trace ((Matrix.diagonal lam) ^ r * K * (Matrix.diagonal lam) ^ (m - r) * K) =
          ∑ i : Fin n, ∑ j : Fin n, lam i ^ r * (K i j) ^ (2 : ℕ) * lam j ^ (m - r) := by
      -- Expand the mixed trace term as a weighted square sum with diagonal weights.
      calc
        Matrix.trace ((Matrix.diagonal lam) ^ r * K * (Matrix.diagonal lam) ^ (m - r) * K)
          = Matrix.trace
              (Matrix.diagonal (fun i ↦ lam i ^ r) * K *
                Matrix.diagonal (fun j ↦ lam j ^ (m - r)) * K) := by
                rw [Matrix.diagonal_pow, Matrix.diagonal_pow, hdiagPow r, hdiagPow (m - r)]
        _ = ∑ i : Fin n, ∑ j : Fin n, lam i ^ r * (K i j) ^ (2 : ℕ) * lam j ^ (m - r) := by
              simpa using
                Matrix.trace_diagonal_mul_mul_eq_sum_sq_of_isSymm
                  (fun i ↦ lam i ^ r)
                  (fun j ↦ lam j ^ (m - r))
                  K (show K.IsSymm from hK)
    have hweighted :
        ∑ i : Fin n, ∑ j : Fin n, lam i ^ r * (K i j) ^ (2 : ℕ) * lam j ^ (m - r)
          ≤
            ∑ i : Fin n, ∑ j : Fin n, lam i ^ m * (K i j) ^ (2 : ℕ) := by
      -- Lemma 6.14 compares each mixed diagonal weight to the pure power weight `lam^m`.
      let pnn : NNReal := ((m - r : ℕ) : NNReal)
      let qnn : NNReal := ((r : ℕ) : NNReal)
      have hpnn : (pnn : ℝ) = (m - r : ℕ) := rfl
      have hqnn : (qnn : ℝ) = (r : ℕ) := rfl
      have hpq : ((pnn + qnn : NNReal) : ℝ) = m := by
        change ((m - r : ℕ) : ℝ) + r = m
        exact_mod_cast (show (m - r) + r = m by omega)
      have hcore :=
        Matrix.sum_mixed_rpow_mul_sq_le
          (p := pnn)
          (q := qnn)
          (show K.IsSymm from hK) hlam
      convert hcore using 1
      · simp [hpnn, hqnn, Real.rpow_natCast]
      · simp [hpq, Real.rpow_natCast]
    have hpair :
        Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K) =
          ∑ i : Fin n, ∑ j : Fin n, lam i ^ m * (K i j) ^ (2 : ℕ) := by
      -- Expand the pure diagonal power weight in the same weighted-square normal form.
      calc
        Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K)
          = Matrix.trace
              (Matrix.diagonal (fun i ↦ lam i ^ m) * K *
                Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) * K) := by
                simp [Matrix.mul_assoc]
        _ = ∑ i : Fin n, ∑ j : Fin n, lam i ^ m * (K i j) ^ (2 : ℕ) * (1 : ℝ) := by
              simpa using
                Matrix.trace_diagonal_mul_mul_eq_sum_sq_of_isSymm
                  (fun i ↦ lam i ^ m)
                  (fun _ : Fin n ↦ (1 : ℝ))
                  K (show K.IsSymm from hK)
        _ = ∑ i : Fin n, ∑ j : Fin n, lam i ^ m * (K i j) ^ (2 : ℕ) := by
              simp
    -- Compare the mixed weighted-square expansion to the pure one and then return to trace form.
    calc
      Matrix.trace ((Matrix.diagonal lam) ^ r * K * (Matrix.diagonal lam) ^ (m - r) * K)
        = ∑ i : Fin n, ∑ j : Fin n, lam i ^ r * (K i j) ^ (2 : ℕ) * lam j ^ (m - r) := hmixed
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, lam i ^ m * (K i j) ^ (2 : ℕ) := hweighted
      _ = Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K) := hpair.symm
  -- Sum the pointwise diagonal-power bound over all `p = 0, ..., m`.
  calc
    (Finset.sum (Finset.range (m + 1)) fun p ↦
      Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K))
      ≤
        Finset.sum (Finset.range (m + 1)) fun _ : ℕ ↦
          Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K) := by
            exact Finset.sum_le_sum fun p hp ↦ hpointwise p hp
    _ = (m + 1 : ℝ) * Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Every factorial-normalized mixed trace coefficient at a
nonnegative diagonal base point is nonnegative. -/
private theorem mixedTraceSum_nonneg
    [Nonempty (Fin n)] (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) (hlam : ∀ i : Fin n, 0 ≤ lam i) (m : ℕ) :
    0 ≤
      ((((Nat.factorial (m + 1)) : ℝ)⁻¹) *
        (Finset.sum (Finset.range (m + 1)) fun p ↦
          Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K))) := by
  have hterm_nonneg :
      ∀ p ∈ Finset.range (m + 1),
        0 ≤ Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K) := by
    intro p hp
    have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hdiagPow (k : ℕ) :
        Matrix.diagonal (lam ^ k) = Matrix.diagonal (fun i ↦ lam i ^ k) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    have hmixed :
        Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K) =
          ∑ i : Fin n, ∑ j : Fin n, lam i ^ p * (K i j) ^ (2 : ℕ) * lam j ^ (m - p) := by
      -- Expand the mixed trace term into its weighted square-sum normal form.
      calc
        Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K)
          = Matrix.trace
              (Matrix.diagonal (fun i ↦ lam i ^ p) * K *
                Matrix.diagonal (fun j ↦ lam j ^ (m - p)) * K) := by
                rw [Matrix.diagonal_pow, Matrix.diagonal_pow, hdiagPow p, hdiagPow (m - p)]
        _ = ∑ i : Fin n, ∑ j : Fin n, lam i ^ p * (K i j) ^ (2 : ℕ) * lam j ^ (m - p) := by
              simpa using
                Matrix.trace_diagonal_mul_mul_eq_sum_sq_of_isSymm
                  (fun i ↦ lam i ^ p)
                  (fun j ↦ lam j ^ (m - p))
                  K (show K.IsSymm from hK)
    have hsum_nonneg :
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, lam i ^ p * (K i j) ^ (2 : ℕ) * lam j ^ (m - p) := by
      refine Finset.sum_nonneg ?_
      intro i hi
      refine Finset.sum_nonneg ?_
      intro j hj
      have hi_nonneg : 0 ≤ lam i ^ p := pow_nonneg (hlam i) _
      have hj_nonneg : 0 ≤ lam j ^ (m - p) := pow_nonneg (hlam j) _
      have hk_nonneg : 0 ≤ (K i j) ^ (2 : ℕ) := by
        exact sq_nonneg (K i j)
      exact mul_nonneg (mul_nonneg hi_nonneg hk_nonneg) hj_nonneg
    rw [hmixed]
    exact hsum_nonneg
  have hsum_nonneg :
      0 ≤
        Finset.sum (Finset.range (m + 1)) fun p ↦
          Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K) := by
    exact Finset.sum_nonneg fun p hp ↦ hterm_nonneg p hp
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum_nonneg

/-- The diagonal power-weight series against `K * K` is summable. -/
private theorem summable_diagonalPowerWeight
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Summable
      (fun m : ℕ ↦ (((Nat.factorial m) : ℝ)⁻¹) *
        Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K)) := by
  let D : (Matrix (Fin n) (Fin n) ℝ) := Matrix.diagonal lam
  let rightMul : (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] (Matrix (Fin n) (Fin n) ℝ) :=
    ⟨LinearMap.mulRight ℝ (K * K), (LinearMap.mulRight ℝ (K * K)).continuous_of_finiteDimensional⟩
  have hdiagPow (m : ℕ) :
      Matrix.diagonal (lam ^ m) = Matrix.diagonal (fun i ↦ lam i ^ m) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have hrightSummable :
      Summable (fun m : ℕ ↦ ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m) * (K * K)) := by
    -- Right multiplication preserves summability of the exponential power series on `D`.
    simpa [rightMul, Matrix.mul_assoc] using (expSeries_summable' (𝕂 := ℝ) D).mapL rightMul
  -- Apply the continuous trace map termwise to the right-multiplied exponential series.
  simpa [D, Matrix.diagonal_pow, hdiagPow, div_eq_mul_inv, Matrix.trace_smul, Matrix.mul_assoc]
    using hrightSummable.mapL (traceCLM (ι := Fin n))

/-- Resumming the diagonal power weights against the exponential
series recovers the exponential diagonal weight exactly. -/
private theorem tsum_diagonalPowerWeight_eq_traceExpSquareWeight
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    ∑' m : ℕ, (((Nat.factorial m) : ℝ)⁻¹) *
        Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K) =
      Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (lam i)) * K * K) := by
  let D : (Matrix (Fin n) (Fin n) ℝ) := Matrix.diagonal lam
  let rightMul : (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] (Matrix (Fin n) (Fin n) ℝ) :=
    ⟨LinearMap.mulRight ℝ (K * K), (LinearMap.mulRight ℝ (K * K)).continuous_of_finiteDimensional⟩
  have hdiagPow (m : ℕ) :
      Matrix.diagonal (lam ^ m) = Matrix.diagonal (fun i ↦ lam i ^ m) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have hdiagExp :
      Matrix.diagonal (exp lam) = Matrix.diagonal (fun i ↦ Real.exp (lam i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Real.exp_eq_exp_ℝ]
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have hrightSummable :
      Summable (fun m : ℕ ↦ ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m) * (K * K)) := by
    -- Right multiplication by the fixed matrix `K * K` preserves summability of the exponential
    -- power series on the diagonal matrix `D`.
    simpa [rightMul, Matrix.mul_assoc] using (expSeries_summable' (𝕂 := ℝ) D).mapL rightMul
  have hexp :
      exp D = ∑' m : ℕ, (((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m := by
    simpa using
      (congrArg (fun f : (Matrix (Fin n) (Fin n) ℝ) → (Matrix (Fin n) (Fin n) ℝ) ↦ f D) (exp_eq_tsum (𝕂 := ℝ) (𝔸 := (Matrix (Fin n) (Fin n) ℝ))))
  have hrightTsum :
      ∑' m : ℕ, ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m) * (K * K) =
        exp D * (K * K) := by
    -- Evaluate the mapped exponential series after pushing it through right multiplication.
    calc
      ∑' m : ℕ, ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m) * (K * K)
        = rightMul (∑' m : ℕ, (((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m) := by
            symm
            simpa [rightMul, Matrix.mul_assoc] using
              rightMul.map_tsum (expSeries_summable' (𝕂 := ℝ) D)
      _ = exp D * (K * K) := by
            rw [hexp]
            rfl
  have htraceTsum :
      ∑' m : ℕ, Matrix.trace ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m * (K * K)) =
        Matrix.trace (exp D * (K * K)) := by
    -- Apply the continuous trace functional termwise to the right-multiplied exponential series.
    calc
      ∑' m : ℕ, Matrix.trace ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m * (K * K))
        = (traceCLM (ι := Fin n))
            (∑' m : ℕ, ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m) * (K * K)) := by
              symm
              simpa only [traceCLM_apply] using!
                (traceCLM (ι := Fin n)).map_tsum hrightSummable
      _ = Matrix.trace (exp D * (K * K)) := by
            rw [hrightTsum, traceCLM_apply]
  calc
    ∑' m : ℕ, (((Nat.factorial m) : ℝ)⁻¹) *
        Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K)
      = ∑' m : ℕ, Matrix.trace ((((Nat.factorial m : ℕ) : ℝ)⁻¹) • D ^ m * (K * K)) := by
          -- Rewrite each diagonal power-weight term as a traced scalar multiple of `D^m * K * K`.
          apply tsum_congr
          intro m
          simp [D, Matrix.diagonal_pow, hdiagPow m, Matrix.trace_smul, Matrix.mul_assoc]
    _ = Matrix.trace (exp D * (K * K)) := htraceTsum
    _ = Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (lam i)) * K * K) := by
          -- Evaluate the exponential of a diagonal matrix entrywise.
          rw [Matrix.exp_diagonal, hdiagExp]
          simp [Matrix.mul_assoc]

/-- The second derivative of the diagonal trace-exponential slice is
the tsum of the second derivatives of the degree-`m + 2` tail coefficients. -/
private theorem diagTraceExpLine_iteratedDerivTwo_eq_tsumTailSecondDeriv
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) :
    iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal lam + t • K))) 0 =
      ∑' m : ℕ,
        iteratedDerivWithin 2
          (fun t : ℝ ↦
            Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
              ((Nat.factorial (m + 2)) : ℝ))
          (Set.Ioo (-1 : ℝ) 1) 0 := by
  let g : ℝ → ℝ := fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal lam + t • K))
  let q : ℝ → ℝ := fun t : ℝ ↦
    Matrix.trace (1 : (Matrix (Fin n) (Fin n) ℝ)) + Matrix.trace (Matrix.diagonal lam + t • K)
  let tail : ℝ → ℝ := fun t : ℝ ↦
    ∑' m : ℕ,
      Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
        ((Nat.factorial (m + 2)) : ℝ)
  have h0I : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    norm_num
  have hsum :
      ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        Summable (fun m : ℕ ↦
          Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
            ((Nat.factorial (m + 2)) : ℝ)) := by
    intro t ht
    exact summable_traceExpTailCoeff lam K t
  have hlocal :
      ∀ k, 1 ≤ k → k ≤ 2 →
        SummableLocallyUniformlyOn
          (fun m : ℕ ↦
            iteratedDerivWithin k
              (fun t : ℝ ↦
                Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
                  ((Nat.factorial (m + 2)) : ℝ))
              (Set.Ioo (-1 : ℝ) 1))
          (Set.Ioo (-1 : ℝ) 1) := by
    intro k hk1 hk2
    interval_cases k
    · simpa using summableLocallyUniformlyOn_iteratedDerivWithin_one_traceExpTailCoeff lam K
    · simpa using summableLocallyUniformlyOn_iteratedDerivWithin_two_traceExpTailCoeff lam K hK
  have hf2 :
      ∀ m k r, k ≤ 2 → r ∈ Set.Ioo (-1 : ℝ) 1 →
        DifferentiableAt ℝ
          (iteratedDerivWithin k
            (fun t : ℝ ↦
              Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
                ((Nat.factorial (m + 2)) : ℝ))
            (Set.Ioo (-1 : ℝ) 1))
          r := by
    intro m k r hk hr
    exact differentiableAt_iteratedDerivWithin_traceExpTailCoeff lam K m k hk hr
  have htail_tsum :
      iteratedDerivWithin 2 tail (Set.Ioo (-1 : ℝ) 1) 0 =
        ∑' m : ℕ,
          iteratedDerivWithin 2
            (fun t : ℝ ↦
              Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
                ((Nat.factorial (m + 2)) : ℝ))
            (Set.Ioo (-1 : ℝ) 1) 0 := by
    -- The locally uniform bounds on the first and second derivatives justify termwise
    -- differentiation of the tail series on the open interval.
    simpa [tail] using
      iteratedDerivWithin_tsum
        (m := 2) (hs := isOpen_Ioo) (x := 0) h0I hsum hlocal hf2
  have htail_eq :
      tail = fun t : ℝ ↦ g t - q t := by
    funext t
    have hsplit :=
      traceExpAffineSlice_eq_traceOne_add_traceLine_add_tsumTail
        (n := n) (A := Matrix.diagonal lam) (B := K) t
    linarith
  have hgWithin : ContDiffWithinAt ℝ 2 g (Set.Ioo (-1 : ℝ) 1) 0 := by
    exact (contDiffAt_two_trace_exp_diagonal_line lam K).contDiffWithinAt
  have hqEq :
      q = fun t : ℝ ↦
        (Matrix.trace (1 : (Matrix (Fin n) (Fin n) ℝ)) + Matrix.trace (Matrix.diagonal lam)) + t * Matrix.trace K := by
    funext t
    simp [q, Matrix.trace_add, Matrix.trace_smul, add_assoc, add_left_comm, add_comm]
  have hqWithin : ContDiffWithinAt ℝ 2 q (Set.Ioo (-1 : ℝ) 1) 0 := by
    -- Rewrite the remainder as an explicit affine scalar function before differentiating it.
    rw [hqEq]
    have hqCont : ContDiff ℝ 2
        (fun t : ℝ ↦
          (Matrix.trace (1 : (Matrix (Fin n) (Fin n) ℝ)) + Matrix.trace (Matrix.diagonal lam)) + t * Matrix.trace K) := by
      fun_prop
    exact hqCont.contDiffAt.contDiffWithinAt
  have hqZero :
      iteratedDerivWithin 2 q (Set.Ioo (-1 : ℝ) 1) 0 = 0 := by
    -- The second derivative of an affine scalar function vanishes.
    have hqOrd :
        iteratedDerivWithin 2 q (Set.Ioo (-1 : ℝ) 1) 0 = iteratedDeriv 2 q 0 := by
      exact
        iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_Ioo (-1 : ℝ) 1)
          (hqWithin.contDiffAt (isOpen_Ioo.mem_nhds h0I))
          h0I
    rw [hqOrd, hqEq]
    have hAffine :
        iteratedDeriv 2
            (fun t : ℝ ↦
              (Matrix.trace (1 : (Matrix (Fin n) (Fin n) ℝ)) + Matrix.trace (Matrix.diagonal lam)) +
                t * Matrix.trace K) 0 =
          0 := by
      have hfun := affineLineIteratedDerivTwo
        (x := Matrix.trace (1 : (Matrix (Fin n) (Fin n) ℝ)) + Matrix.trace (Matrix.diagonal lam))
        (u := Matrix.trace K)
      simpa [smul_eq_mul] using congrArg (fun g : ℝ → ℝ ↦ g 0) hfun
    simpa using hAffine
  have htail_within :
      iteratedDerivWithin 2 tail (Set.Ioo (-1 : ℝ) 1) 0 =
        iteratedDerivWithin 2 g (Set.Ioo (-1 : ℝ) 1) 0 := by
    -- Subtracting the affine part does not change the second derivative.
    rw [htail_eq]
    change iteratedDerivWithin 2 (g - q) (Set.Ioo (-1 : ℝ) 1) 0 =
      iteratedDerivWithin 2 g (Set.Ioo (-1 : ℝ) 1) 0
    rw [iteratedDerivWithin_sub h0I (uniqueDiffOn_Ioo (-1 : ℝ) 1) hgWithin hqWithin, hqZero,
      sub_zero]
  calc
    iteratedDeriv 2 g 0 = iteratedDerivWithin 2 g (Set.Ioo (-1 : ℝ) 1) 0 := by
      symm
      exact
        iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_Ioo (-1 : ℝ) 1)
          (contDiffAt_two_trace_exp_diagonal_line lam K)
          h0I
    _ = iteratedDerivWithin 2 tail (Set.Ioo (-1 : ℝ) 1) 0 := htail_within.symm
    _ =
        ∑' m : ℕ,
          iteratedDerivWithin 2
            (fun t : ℝ ↦
              Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
                ((Nat.factorial (m + 2)) : ℝ))
            (Set.Ioo (-1 : ℝ) 1) 0 := htail_tsum

/-- Once the shifted diagonal entries are nonnegative, the diagonal
trace-exponential slice has the direct second-derivative bound by the exponential-weighted
quadratic trace. -/
private theorem diagTraceExpLine_secondDeriv_le_traceExpSquareWeight_nonneg
    [Nonempty (Fin n)] (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) (hlam : ∀ i : Fin n, 0 ≤ lam i) :
    iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal lam + t • K))) 0 ≤
      Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (lam i)) * K * K) := by
  let term : ℕ → ℝ := fun m ↦
    iteratedDerivWithin 2
      (fun t : ℝ ↦
        Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
          ((Nat.factorial (m + 2)) : ℝ))
      (Set.Ioo (-1 : ℝ) 1) 0
  let bound : ℕ → ℝ := fun m ↦
    (((Nat.factorial m) : ℝ)⁻¹) *
      Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K)
  have h0I : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    norm_num
  have htermEq :
      ∀ m : ℕ,
        term m =
          (((Nat.factorial (m + 1)) : ℝ)⁻¹) *
            (Finset.sum (Finset.range (m + 1)) fun p ↦
              Matrix.trace
                ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K)) := by
    intro m
    -- Normalize the tail coefficient once so the order-2 comparison can reuse the same
    -- the power-trace formula expansion in both the upper-bound and nonnegativity branches.
    rw [show term m =
        iteratedDerivWithin 2
          (fun t : ℝ ↦
            Matrix.trace ((Matrix.diagonal lam + t • K) ^ (m + 2)) /
              ((Nat.factorial (m + 2)) : ℝ))
          (Set.Ioo (-1 : ℝ) 1) 0 by rfl]
    rw [iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioo (-1 : ℝ) 1)
      (traceExpTailCoeff_contDiffAtTwo lam K m 0) h0I]
    simpa using powerTraceTailCoeff_iteratedDerivTwo_eq_mixedTraceSum lam K hK m
  have hterm :
      ∀ m : ℕ, term m ≤ bound m := by
    intro m
    -- Rewrite the coefficient at `0` with the power-trace formula and then apply the diagonal
    -- power-weight majorization.
    rw [htermEq m]
    have hfactor_nonneg : 0 ≤ (((Nat.factorial (m + 1)) : ℝ)⁻¹) := by
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    have hfactorial_pos : 0 < ((Nat.factorial m) : ℝ) := by
      exact Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hmain :
        (((Nat.factorial (m + 1)) : ℝ)⁻¹) *
            (Finset.sum (Finset.range (m + 1)) fun p ↦
              Matrix.trace ((Matrix.diagonal lam) ^ p * K * (Matrix.diagonal lam) ^ (m - p) * K))
          ≤
            (((Nat.factorial (m + 1)) : ℝ)⁻¹) *
              ((m + 1 : ℝ) *
                Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K)) := by
      exact mul_le_mul_of_nonneg_left
        (mixedTraceSum_le_diagonalPowerWeight lam K hK hlam m)
        hfactor_nonneg
    have hcoeff :
        (((Nat.factorial (m + 1)) : ℝ)⁻¹) *
            ((m + 1 : ℝ) * Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K)) =
          bound m := by
      rw [show bound m =
          (((Nat.factorial m) : ℝ)⁻¹) *
            Matrix.trace (Matrix.diagonal (fun i ↦ lam i ^ m) * K * K) by rfl]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hfactorial_pos.ne']
    exact hmain.trans_eq hcoeff
  have hnonneg :
      ∀ m : ℕ, 0 ≤ term m := by
    intro m
    rw [htermEq m]
    exact mixedTraceSum_nonneg lam K hK hlam m
  have hboundSummable : Summable bound := by
    exact summable_diagonalPowerWeight lam K
  have htermSummable : Summable term := by
    exact Summable.of_nonneg_of_le hnonneg hterm hboundSummable
  -- the second-derivative exchange is now isolated in the tail-tsum rewrite,
  -- so the closing step is purely coefficientwise comparison and exponential resummation.
  calc
    iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal lam + t • K))) 0
      = ∑' m : ℕ, term m := by
          simpa [term] using diagTraceExpLine_iteratedDerivTwo_eq_tsumTailSecondDeriv lam K hK
    _ ≤ ∑' m : ℕ, bound m := by
          exact htermSummable.tsum_le_tsum hterm hboundSummable
    _ = Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (lam i)) * K * K) := by
          simpa [bound] using tsum_diagonalPowerWeight_eq_traceExpSquareWeight lam K

/-- For a real diagonal base point and a symmetric direction `K` in nonempty finite
dimension, the second derivative of the trace-exponential slice is bounded by
`trace (diagonal (exp ∘ eig) * K * K)`. -/
theorem iteratedDeriv_two_trace_exp_diagonal_line_le
    {n : ℕ} [Nonempty (Fin n)] (eig : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) :
    iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal eig + t • K))) 0 ≤
      Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) := by
  let c : ℝ := ∑ i : Fin n, |eig i|
  let lam : Fin n → ℝ := fun i ↦ eig i + c
  have hlam : ∀ i : Fin n, 0 ≤ lam i := by
    -- The absolute-value shift dominates every negative diagonal entry.
    intro i
    have hi : |eig i| ≤ c := by
      dsimp [c]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (eig j)) (Finset.mem_univ i)
    dsimp [lam]
    linarith [neg_abs_le (eig i), hi]
  have hcore :
      iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal lam + t • K))) 0 ≤
        Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (lam i)) * K * K) :=
    diagTraceExpLine_secondDeriv_le_traceExpSquareWeight_nonneg lam K hK hlam
  have hsecondScale :
      iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal lam + t • K))) 0 =
        Real.exp c *
          iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal eig + t • K))) 0 := by
    have hfun :
        (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal lam + t • K))) =
          fun t : ℝ ↦ Real.exp c * Matrix.trace (exp (Matrix.diagonal eig + t • K)) := by
      funext t
      simpa [lam] using traceExpDiagonalShift_eq_exp_mul_traceExp eig K c t
    -- Differentiate the shifted-slice equality after pulling out the constant scalar factor.
    calc
      iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal lam + t • K))) 0
          =
            iteratedDeriv 2
              (fun t : ℝ ↦ Real.exp c * Matrix.trace (exp (Matrix.diagonal eig + t • K))) 0 := by
              rw [hfun]
      _ = Real.exp c *
            iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal eig + t • K))) 0 := by
              rw [iteratedDeriv_const_mul_field]
  have htraceScale :
      Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (lam i)) * K * K) =
        Real.exp c * Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) := by
    simpa [lam] using traceExpSquareWeight_shift_eq_exp_mul eig K c
  have hscaled :
      Real.exp c *
          iteratedDeriv 2 (fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal eig + t • K))) 0 ≤
        Real.exp c * Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) := by
    simpa [hsecondScale, htraceScale] using hcore
  -- Cancel the positive scalar factor introduced by the shift.
  exact le_of_mul_le_mul_left hscaled (Real.exp_pos c)

end Frobenius

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- The weighted diagonal variance plus the weighted off-diagonal
column energy is bounded by the squared ambient Euclidean operator norm. -/
private theorem weightedVarianceAddOffDiagColumnEnergy_le_l2OperatorNorm_sq
    {n : ℕ} [Nonempty (Fin n)]
    (p : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1) :
    ((∑ i : Fin n, p i * (K i i) ^ (2 : ℕ)) - (∑ i : Fin n, p i * K i i) ^ (2 : ℕ)) +
        ∑ i : Fin n, p i * ((Finset.univ.erase i).sum fun j : Fin n ↦ (K j i) ^ (2 : ℕ)) ≤
      ‖K‖ ^ (2 : ℕ) := by
  have hvariance_le :
      ((∑ i : Fin n, p i * (K i i) ^ (2 : ℕ)) - (∑ i : Fin n, p i * K i i) ^ (2 : ℕ)) +
          ∑ i : Fin n, p i * ((Finset.univ.erase i).sum fun j : Fin n ↦ (K j i) ^ (2 : ℕ)) ≤
        (∑ i : Fin n, p i * (K i i) ^ (2 : ℕ)) +
          ∑ i : Fin n, p i * ((Finset.univ.erase i).sum fun j : Fin n ↦ (K j i) ^ (2 : ℕ)) := by
    -- Drop the nonnegative square of the weighted diagonal mean.
    nlinarith [sq_nonneg (∑ i : Fin n, p i * K i i)]
  have hcolumn_decomp :
      (∑ i : Fin n, p i * (K i i) ^ (2 : ℕ)) +
          ∑ i : Fin n, p i * ((Finset.univ.erase i).sum fun j : Fin n ↦ (K j i) ^ (2 : ℕ)) =
        ∑ i : Fin n, p i * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := by
    -- Split each weighted column energy into its diagonal summand and the remaining off-diagonal
    -- part.
    calc
      (∑ i : Fin n, p i * (K i i) ^ (2 : ℕ)) +
          ∑ i : Fin n, p i * ((Finset.univ.erase i).sum fun j : Fin n ↦ (K j i) ^ (2 : ℕ))
        = ∑ i : Fin n,
            (p i * (K i i) ^ (2 : ℕ) +
              p i * ((Finset.univ.erase i).sum fun j : Fin n ↦ (K j i) ^ (2 : ℕ))) := by
              rw [Finset.sum_add_distrib]
      _ = ∑ i : Fin n,
            p i * ((K i i) ^ (2 : ℕ) +
              (Finset.univ.erase i).sum (fun j : Fin n ↦ (K j i) ^ (2 : ℕ))) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
      _ = ∑ i : Fin n, p i * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [← Finset.sum_erase_add (s := Finset.univ) (a := i)
                (f := fun j : Fin n ↦ (K j i) ^ (2 : ℕ)) (by simp)]
              ring
  -- Once the diagonal/off-diagonal split is recombined into the full column energy,
  -- the existing weighted column bound closes the estimate.
  calc
    ((∑ i : Fin n, p i * (K i i) ^ (2 : ℕ)) - (∑ i : Fin n, p i * K i i) ^ (2 : ℕ)) +
        ∑ i : Fin n, p i * ((Finset.univ.erase i).sum fun j : Fin n ↦ (K j i) ^ (2 : ℕ))
      ≤ (∑ i : Fin n, p i * (K i i) ^ (2 : ℕ)) +
          ∑ i : Fin n, p i * ((Finset.univ.erase i).sum fun j : Fin n ↦ (K j i) ^ (2 : ℕ)) :=
        hvariance_le
    _ = ∑ i : Fin n, p i * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := hcolumn_decomp
    _ ≤ ‖K‖ ^ (2 : ℕ) := sum_weighted_sq_col_le_l2_opNorm_sq p K hp_nonneg hp_sum

/-- The diagonal trace-exponential partition function is positive in
positive dimension. -/
private theorem diagTraceExpPartition_pos
    {n : ℕ} [Nonempty (Fin n)] (eig : Fin n → ℝ) :
    0 < ∑ i : Fin n, Real.exp (eig i) := by
  let i0 : Fin n := Classical.choice ‹Nonempty (Fin n)›
  -- Keep one strictly positive exponential summand and dominate it by the full finite sum.
  have hi0 : 0 < Real.exp (eig i0) := Real.exp_pos _
  exact lt_of_lt_of_le hi0 <|
    Finset.single_le_sum
      (fun i _ ↦ (Real.exp_pos (eig i)).le)
      (Finset.mem_univ i0)

/-- The softmax weights built from the diagonal slice form a
probability vector. -/
private theorem softmaxWeights_nonneg_sum_one
    {n : ℕ} [Nonempty (Fin n)] (eig : Fin n → ℝ) :
    let Z := ∑ i : Fin n, Real.exp (eig i)
    let p : Fin n → ℝ := fun i ↦ Real.exp (eig i) / Z
    (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 := by
  let Z := ∑ i : Fin n, Real.exp (eig i)
  let p : Fin n → ℝ := fun i ↦ Real.exp (eig i) / Z
  have hZ : 0 < Z := diagTraceExpPartition_pos eig
  have hZinv : Z * Z⁻¹ = 1 := by
    field_simp [hZ.ne']
  constructor
  · -- Each softmax weight is a nonnegative exponential divided by the positive partition sum.
    intro i
    exact div_nonneg (Real.exp_nonneg (eig i)) hZ.le
  · -- Summing the weights collapses back to the partition sum and then to `1`.
    calc
      ∑ i : Fin n, p i = ∑ i : Fin n, Real.exp (eig i) * Z⁻¹ := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [p, Z, div_eq_mul_inv]
      _ = (∑ i : Fin n, Real.exp (eig i)) * Z⁻¹ := by
        rw [Finset.sum_mul]
      _ = 1 := by
        simpa [Z] using hZinv

/-- The second scalar derivative of `Real.log` is the negative
inverse square. -/
private theorem iteratedDerivTwo_log_eq_neg_inv_sq {s : ℝ} (_hs : s ≠ 0) :
    iteratedDeriv 2 Real.log s = -((s ^ (2 : ℕ))⁻¹) := by
  have hderiv_log : deriv Real.log = fun x : ℝ ↦ x⁻¹ := by
    ext x
    rw [Real.deriv_log]
  calc
    iteratedDeriv 2 Real.log s = deriv (deriv Real.log) s := by
      simp [iteratedDeriv_succ]
    _ = deriv (fun x : ℝ ↦ x⁻¹) s := by
      rw [hderiv_log]
    _ = -((s ^ (2 : ℕ))⁻¹) := by
      rw [deriv_inv]

/-- The exponential-weighted quadratic trace is bounded by the
partition function times the squared ambient Euclidean operator norm. -/
private theorem traceExpSquareWeight_le_partition_mul_l2OperatorNorm_sq
    {n : ℕ} [Nonempty (Fin n)] (eig : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) :
    Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) ≤
      (∑ i : Fin n, Real.exp (eig i)) * ‖K‖ ^ (2 : ℕ) := by
  let Z : ℝ := ∑ i : Fin n, Real.exp (eig i)
  let p : Fin n → ℝ := fun i ↦ Real.exp (eig i) / Z
  have hZ : 0 < Z := diagTraceExpPartition_pos eig
  rcases softmaxWeights_nonneg_sum_one eig with ⟨hp_nonneg, hp_sum⟩
  have hsymm : ∀ i j : Fin n, K i j = K j i := by
    intro i j
    have hij : K j i = K i j := by
      simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hK
    exact hij.symm
  have htraceExpand :
      Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) =
        ∑ i : Fin n, Real.exp (eig i) * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := by
    -- Rewrite the weighted trace as the exponential-weighted column energy average.
    calc
      Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K)
          =
        Matrix.trace
          (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K *
            Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) * K) := by
              simp [Matrix.mul_assoc]
      _ =
        ∑ i : Fin n, ∑ j : Fin n, Real.exp (eig i) * (K i j) ^ (2 : ℕ) * (1 : ℝ) := by
          simpa using
            Matrix.trace_diagonal_mul_mul_eq_sum_sq_of_isSymm
              (fun i ↦ Real.exp (eig i))
              (fun _ : Fin n ↦ (1 : ℝ))
              K (show K.IsSymm from hK)
      _ = ∑ i : Fin n, ∑ j : Fin n, Real.exp (eig i) * (K j i) ^ (2 : ℕ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [hsymm i j]
            simp
      _ = ∑ i : Fin n, Real.exp (eig i) * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := by
            symm
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [Finset.mul_sum]
  have htraceWeighted :
      Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) =
        Z * ∑ i : Fin n, p i * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := by
    -- Normalize the exponential weights into the softmax probabilities.
    calc
      Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K)
          = ∑ i : Fin n, Real.exp (eig i) * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := htraceExpand
      _ = ∑ i : Fin n, (Z * p i) * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hiZ : Z * p i = Real.exp (eig i) := by
              dsimp [p, Z]
              field_simp [hZ.ne']
            rw [hiZ]
      _ = ∑ i : Fin n, Z * (p i * ∑ j : Fin n, (K j i) ^ (2 : ℕ)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = Z * ∑ i : Fin n, p i * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := by
            symm
            rw [Finset.mul_sum]
  have hweighted :
      ∑ i : Fin n, p i * ∑ j : Fin n, (K j i) ^ (2 : ℕ) ≤ ‖K‖ ^ (2 : ℕ) :=
    sum_weighted_sq_col_le_l2_opNorm_sq p K hp_nonneg hp_sum
  have hmul := mul_le_mul_of_nonneg_left hweighted hZ.le
  -- The weighted column-energy estimate closes the comparison after undoing the softmax scaling.
  calc
    Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K)
        = Z * ∑ i : Fin n, p i * ∑ j : Fin n, (K j i) ^ (2 : ℕ) := htraceWeighted
    _ ≤ Z * (‖K‖ ^ (2 : ℕ)) := hmul
    _ = (∑ i : Fin n, Real.exp (eig i)) * ‖K‖ ^ (2 : ℕ) := by
          simp [Z]

/-- At a real diagonal base point in nonempty finite dimension, the second derivative
of the log-trace-exponential slice in a symmetric direction is bounded by the square of
the Euclidean operator norm of that direction. -/
theorem iteratedDeriv_two_log_trace_exp_diagonal_line_le_l2_opNorm_sq
    {n : ℕ} [Nonempty (Fin n)] (eig : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Matrix.transpose K = K) :
    iteratedDeriv 2
      (fun t : ℝ ↦ Real.log (Matrix.trace (exp (Matrix.diagonal eig + t • K)))) 0 ≤
        ‖K‖ ^ (2 : ℕ) := by
  let g : ℝ → ℝ := fun t : ℝ ↦ Matrix.trace (exp (Matrix.diagonal eig + t • K))
  let Z : ℝ := ∑ i : Fin n, Real.exp (eig i)
  have hZ : 0 < Z := diagTraceExpPartition_pos eig
  have hg0 : g 0 = Z := by
    -- Evaluate the partition function on the diagonal model at the base point.
    calc
      g 0 = Matrix.trace (exp (Matrix.diagonal eig)) := by
        simp [g]
      _ = ∑ i : Fin n, exp (eig i) := by
        simp [Matrix.exp_diagonal]
      _ = Z := by
        simp [Z, Real.exp_eq_exp_ℝ]
  have hcont_g : ContDiffAt ℝ 2 g 0 := by
    -- use the dedicated ambient diagonal-line bridge so the scalar chain rule
    -- never leaves the Frobenius matrix surface.
    simpa [g] using contDiffAt_two_trace_exp_diagonal_line eig K
  have hcomp :
      iteratedDeriv 2 (fun t : ℝ ↦ Real.log (g t)) 0 =
        iteratedDeriv 2 Real.log (g 0) * deriv g 0 ^ (2 : ℕ) +
          deriv Real.log (g 0) * iteratedDeriv 2 g 0 := by
    -- Apply the scalar second-order chain rule once the trace-exponential slice is known to be
    -- `C²`.
    simpa [Function.comp_def] using
      (iteratedDeriv_comp_two
        (g := Real.log)
        (f := g)
        (x := 0)
        (show ContDiffAt ℝ 2 (fun s : ℝ ↦ Real.log s) (g 0) by
          simpa using
            (Real.contDiffAt_log.2 (show g 0 ≠ 0 by rw [hg0]; exact hZ.ne') :
              ContDiffAt ℝ 2 (fun s : ℝ ↦ Real.log s) (g 0)))
        hcont_g)
  have hlog₂ :
      iteratedDeriv 2 Real.log (g 0) = -((g 0 ^ (2 : ℕ))⁻¹) := by
    exact iteratedDerivTwo_log_eq_neg_inv_sq (show g 0 ≠ 0 by rw [hg0]; exact hZ.ne')
  have hlog' : deriv Real.log (g 0) = (g 0)⁻¹ := by
    rw [Real.deriv_log]
  have hg''bound :
      iteratedDeriv 2 g 0 ≤ g 0 * (‖K‖ ^ (2 : ℕ)) := by
    have hg''trace :
        iteratedDeriv 2 g 0 ≤
          Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) := by
      -- first prove the direct weighted-trace bound for `g''(0)`.
      simpa [g] using iteratedDeriv_two_trace_exp_diagonal_line_le eig K hK
    have htraceBound :
        Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K) ≤
          g 0 * (‖K‖ ^ (2 : ℕ)) := by
      -- The weighted quadratic trace is at most the partition function times `‖K‖²`.
      calc
        Matrix.trace (Matrix.diagonal (fun i ↦ Real.exp (eig i)) * K * K)
            ≤ (∑ i : Fin n, Real.exp (eig i)) * ‖K‖ ^ (2 : ℕ) :=
              traceExpSquareWeight_le_partition_mul_l2OperatorNorm_sq eig K hK
        _ = g 0 * (‖K‖ ^ (2 : ℕ)) := by
              rw [hg0]
    exact hg''trace.trans htraceBound
  have hdropSquare :
      iteratedDeriv 2 (fun t : ℝ ↦ Real.log (g t)) 0 ≤ (g 0)⁻¹ * iteratedDeriv 2 g 0 := by
    rw [hcomp, hlog₂, hlog']
    have hsq_nonneg : 0 ≤ deriv g 0 ^ (2 : ℕ) := sq_nonneg (deriv g 0)
    have hsqInv_nonneg : 0 ≤ (g 0 ^ (2 : ℕ))⁻¹ := by
      exact inv_nonneg.mpr (sq_nonneg (g 0))
    have hneg :
        -((g 0 ^ (2 : ℕ))⁻¹) * deriv g 0 ^ (2 : ℕ) ≤ 0 := by
      nlinarith
    have hadd :=
      add_le_add_right hneg ((g 0)⁻¹ * iteratedDeriv 2 g 0)
    simpa [add_assoc, add_comm, add_left_comm] using hadd
  have hnorm :
      (g 0)⁻¹ * iteratedDeriv 2 g 0 ≤ ‖K‖ ^ (2 : ℕ) := by
    have hginv_nonneg : 0 ≤ (g 0)⁻¹ := by
      rw [hg0]
      exact inv_nonneg.mpr hZ.le
    have hmul := mul_le_mul_of_nonneg_left hg''bound hginv_nonneg
    calc
      (g 0)⁻¹ * iteratedDeriv 2 g 0 ≤ (g 0)⁻¹ * (g 0 * ‖K‖ ^ (2 : ℕ)) := hmul
      _ = ((g 0)⁻¹ * g 0) * ‖K‖ ^ (2 : ℕ) := by ring
      _ = ‖K‖ ^ (2 : ℕ) := by
            rw [inv_mul_cancel₀ (show g 0 ≠ 0 by rw [hg0]; exact hZ.ne'), one_mul]
  simpa [g] using hdropSquare.trans hnorm

end L2Operator

end Matrix
