/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Order.Filter.AtTopBot.Interval
public import ReasLib.MeasureTheory.Function.L2
public import ReasLib.Analysis.InnerProductSpace.Orthonormal

/-!
# Fourier series on the additive circle

For a continuous complex-valued function on a circle of positive period,
symmetric Fourier partial sums converge in `L²` and converge uniformly
when the coefficients are absolutely summable. Parseval's identity gives
the squared `L²` norm as the sum of squared coefficient norms.

On the unit circle, trigonometric polynomials satisfy finite Fourier
inversion and Plancherel identities and approximate every continuous
complex-valued function in the uniform norm.

## References

* Terence Tao, *Analysis II*, Chapter 5.
-/

@[expose] public section

namespace ContinuousMap

variable {T : ℝ} [Fact (0 < T)]

/-- The Fourier series of a continuous complex-valued function sums to its L² embedding. -/
lemma hasSum_fourier_series_toLp
    (f : C(AddCircle T, ℂ)) :
    HasSum
      (fun n : ℤ => (fourierCoeff f n) • (fourierLp (T := T) (p := 2) n))
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) := by
  have hsum :=
    hasSum_fourier_series_L2 (T := T)
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
  simp_rw [fourierCoeff_toLp (T := T) (f := f)] at hsum
  exact hsum

/-- The symmetric Fourier partial sums of a continuous complex-valued function converge
to its L² embedding. -/
lemma tendsto_symmetric_fourier_sums_toLp
    (f : C(AddCircle T, ℂ)) :
    Filter.Tendsto
      (fun N : ℕ =>
        Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun n => (fourierCoeff f n) • (fourierLp (T := T) (p := 2) n)))
      Filter.atTop
      (nhds (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)) := by
  have hsum :
      Filter.Tendsto
        (fun s : Finset ℤ =>
          Finset.sum s
            (fun n => (fourierCoeff f n) • (fourierLp (T := T) (p := 2) n)))
        Filter.atTop
        (nhds (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)) :=
    hasSum_fourier_series_toLp f
  exact hsum.comp Finset.tendsto_Icc_neg

/-- The L² norm of the error of symmetric Fourier partial sums tends to zero. -/
lemma tendsto_norm_sub_symmetric_fourier_sums_toLp
    (f : C(AddCircle T, ℂ)) :
    Filter.Tendsto
      (fun N : ℕ =>
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) -
          (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourierLp (T := T) (p := 2) n)))‖)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hpartial := tendsto_symmetric_fourier_sums_toLp f
  have hsub :
      Filter.Tendsto
        (fun N : ℕ =>
          (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) -
            (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
              (fun n => (fourierCoeff f n) • (fourierLp (T := T) (p := 2) n))))
        Filter.atTop
        (nhds
          ((ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) -
            (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f))) :=
    tendsto_const_nhds.sub hpartial
  have hnorm :
      Filter.Tendsto
        (fun N : ℕ =>
          ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) -
            (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
              (fun n => (fourierCoeff f n) • (fourierLp (T := T) (p := 2) n)))‖)
        Filter.atTop
        (nhds
          ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) -
            (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)‖) :=
    hsub.norm
  simpa using hnorm

/-- The symmetric Fourier partial sums of a continuous complex-valued function with
summable Fourier coefficients converge in the uniform norm. -/
lemma tendsto_symmetric_fourier_sums_of_summable
    (f : C(AddCircle T, ℂ))
    (hcoeff : Summable (fun n : ℤ => fourierCoeff f n)) :
    Filter.Tendsto
      (fun N : ℕ =>
        Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun n => (fourierCoeff f n) • (fourier (T := T) n)))
      Filter.atTop
      (nhds f) := by
  have hsum :
      HasSum
        (fun n : ℤ => (fourierCoeff f n) • (fourier (T := T) n))
        f :=
    hasSum_fourier_series_of_summable (T := T) (f := f) hcoeff
  have hsum_tendsto :
      Filter.Tendsto
        (fun s : Finset ℤ =>
          Finset.sum s (fun n => (fourierCoeff f n) • (fourier (T := T) n)))
        Filter.atTop
        (nhds f) :=
    hsum
  exact hsum_tendsto.comp Finset.tendsto_Icc_neg

/-- The uniform norm of the error of symmetric Fourier partial sums tends to zero
when the norms of the Fourier coefficients are summable. -/
theorem tendsto_norm_sub_symmetric_fourier_sums_of_summable_norm
    (f : C(AddCircle T, ℂ))
    (habs : Summable (fun n : ℤ => ‖fourierCoeff f n‖)) :
    Filter.Tendsto
      (fun N : ℕ =>
        ‖f -
          (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourier (T := T) n)))‖)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hpartial := tendsto_symmetric_fourier_sums_of_summable f habs.of_norm
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hpartial
  simpa only [norm_sub_rev] using hnorm

/-- The squared norms of the Fourier coefficients of a continuous complex-valued
function sum to the integral of the squared norm of its L² representative. -/
lemma hasSum_sq_fourierCoeff_toLp
    (f : C(AddCircle T, ℂ)) :
    HasSum
      (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2)
      (∫ t : AddCircle T,
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) t‖ ^ 2
          ∂AddCircle.haarAddCircle) := by
  have hsum :=
    hasSum_sq_fourierCoeff (T := T)
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
  simp_rw [fourierCoeff_toLp (T := T) (f := f)] at hsum
  exact hsum

/-- The sum of the squared norms of the Fourier coefficients of a continuous
complex-valued function equals the square of its L² norm. -/
lemma tsum_sq_fourierCoeff_eq_norm_sq_toLp
    (f : C(AddCircle T, ℂ)) :
    (∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2) =
      ‖ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f‖ ^ 2 := by
  have hsum := hasSum_sq_fourierCoeff_toLp f
  have hnorm := MeasureTheory.L2.norm_sq_eq_integral_norm_sq
    (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
  calc
    (∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2) =
        ∫ t : AddCircle T,
          ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) t‖ ^ 2
            ∂AddCircle.haarAddCircle := hsum.tsum_eq
    _ = ‖ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f‖ ^ 2 := by
      simpa using hnorm.symm

/-- The squared norms of the Fourier coefficients of a continuous complex-valued
function are summable. -/
lemma summable_sq_fourierCoeff
    (f : C(AddCircle T, ℂ)) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) :=
  (hasSum_sq_fourierCoeff_toLp f).summable

/-- The squared norms of the Fourier coefficients of a continuous complex-valued
function are summable, and their sum equals the square of its L² norm. -/
theorem norm_sq_toLp_eq_tsum_sq_fourierCoeff
    (f : C(AddCircle T, ℂ)) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) ∧
      ‖ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f‖ ^ 2 =
        ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 := by
  constructor
  · exact summable_sq_fourierCoeff f
  · simpa using (tsum_sq_fourierCoeff_eq_norm_sq_toLp f).symm

end ContinuousMap

/-- The exponential mode `x ↦ exp(2π i n x)` is continuous and `1`-periodic on `ℝ`. -/
lemma AddCircle.continuous_periodic_fourier_exp (n : ℤ) :
    Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) ∧
      Function.Periodic (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) 1 := by
  constructor
  · continuity
  · intro x
    have hphase :
        2 * Real.pi * Complex.I * (n : ℂ) * (((x + 1 : ℝ) : ℂ)) =
          2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) + n * (2 * Real.pi * Complex.I) := by
      calc
        2 * Real.pi * Complex.I * (n : ℂ) * (((x + 1 : ℝ) : ℂ))
            = 2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + 1) := by simp
        _ = 2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) + n * (2 * Real.pi * Complex.I) := by
              ring
    calc
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((x + 1 : ℝ) : ℂ)))
          = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) + n * (2 * Real.pi * Complex.I)) := by
              rw [hphase]
      _ = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
            Complex.exp (n * (2 * Real.pi * Complex.I)) := by rw [Complex.exp_add]
      _ = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by simp

/-- A continuous function on the unit circle is a trigonometric polynomial if it is
a linear combination of Fourier characters with frequencies in a bounded symmetric interval. -/
def IsTrigonometricPolynomial (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  ∃ N : ℕ, ∃ c : ℤ → ℂ,
    f = Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => c n • fourier n)

namespace ContinuousMap

variable {T : ℝ} [Fact (0 < T)]

/-- The Fourier series term of a continuous function at an integer frequency is its
Fourier coefficient multiplied by the corresponding continuous Fourier character. -/
noncomputable def fourierSeriesTerm (f : C(AddCircle T, ℂ)) :
    ℤ → C(AddCircle T, ℂ) :=
  fun n => fourierCoeff f n • fourier n

/-- Evaluation of a continuous Fourier series term is the Fourier coefficient times
the value of the corresponding Fourier character. -/
theorem fourierSeriesTerm_apply (f : C(AddCircle T, ℂ)) (n : ℤ) (x : AddCircle T) :
    fourierSeriesTerm f n x = fourierCoeff f n * fourier n x := by
  rfl

/-- The Fourier coefficient of a continuous function equals the inner product of the
corresponding Fourier mode with its L² embedding. -/
lemma fourierCoeff_eq_inner_fourierLp_toLp
    (f : C(AddCircle T, ℂ)) (n : ℤ) :
    fourierCoeff f n =
      inner ℂ (fourierLp (T := T) (p := 2) n)
        (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) := by
  calc
    fourierCoeff f n
        = fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) n := by
            simpa using (fourierCoeff_toLp (T := T) (f := f) n).symm
    _ = (fourierBasis (T := T)).repr
          (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) n := by
          simpa using (fourierBasis_repr (T := T)
            (f := (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)) (i := n)).symm
    _ = inner ℂ ((fourierBasis (T := T)) n)
          (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) := by
          simpa using (HilbertBasis.repr_apply_apply (fourierBasis (T := T))
            (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) n)
    _ = inner ℂ (fourierLp (T := T) (p := 2) n)
          (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) := by
          simp [coe_fourierBasis]

end ContinuousMap

/-- If `f` is a trigonometric polynomial, then `f` equals a finite sum of its Fourier-series
terms (Fourier inversion in the finite case). -/
theorem IsTrigonometricPolynomial.fourier_inversion
    (f : C(AddCircle (1 : ℝ), ℂ)) (hf : IsTrigonometricPolynomial f) :
    ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∉ s → fourierCoeff f n = 0) ∧
      f = Finset.sum s (fun n => ContinuousMap.fourierSeriesTerm f n) := by
  rcases hf with ⟨N, c, hrepr⟩
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hreprLp :
      ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f =
        Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k) := by
    have h := congrArg (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ) hrepr
    simpa [s, map_sum] using h
  have hcoeff_on : ∀ n : ℤ, n ∈ s → fourierCoeff f n = c n := by
    intro n hn
    rw [ContinuousMap.fourierCoeff_eq_inner_fourierLp_toLp]
    rw [hreprLp]
    simpa using (orthonormal_fourier (T := (1 : ℝ))).inner_right_sum c hn
  have hcoeff_off : ∀ n : ℤ, n ∉ s → fourierCoeff f n = 0 := by
    intro n hn
    rw [ContinuousMap.fourierCoeff_eq_inner_fourierLp_toLp]
    rw [hreprLp]
    simpa using (orthonormal_fourier (T := (1 : ℝ))).inner_right_sum_of_notMem s c hn
  refine ⟨s, hcoeff_off, ?_⟩
  calc
    f = Finset.sum s (fun n => c n • fourier n) := by
      simpa [s] using hrepr
    _ = Finset.sum s (fun n => ContinuousMap.fourierSeriesTerm f n) := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      simp [ContinuousMap.fourierSeriesTerm, hcoeff_on n hn]

/-- If `f` is a trigonometric polynomial, then the finite Parseval/Plancherel identity holds:
the `L²` norm identity on `AddCircle` equals a finite sum of squared Fourier coefficients. -/
theorem IsTrigonometricPolynomial.plancherel
    (f : C(AddCircle (1 : ℝ), ℂ)) (hf : IsTrigonometricPolynomial f) :
    ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∉ s → fourierCoeff f n = 0) ∧
      (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
        ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) =
        Finset.sum s (fun n => ‖fourierCoeff f n‖ ^ (2 : ℕ)) := by
  rcases IsTrigonometricPolynomial.fourier_inversion f hf with ⟨s, hOff, _⟩
  have hOffCoeff : ∀ n : ℤ, n ∉ s → fourierCoeff f n = 0 := by
    intro n hn
    exact hOff n hn
  have hParsevalCoeff :
      (∑' n : ℤ, ‖fourierCoeff f n‖ ^ (2 : ℕ)) =
        (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
          ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) := by
    have htsum :=
      tsum_sq_fourierCoeff (T := (1 : ℝ))
        (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
    have hcoeffNorm :
        ∀ n : ℤ,
          ‖fourierCoeff f n‖ ^ (2 : ℕ) =
            ‖fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) n‖ ^
              (2 : ℕ) := by
      intro n
      simpa using congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
        (fourierCoeff_toLp (T := (1 : ℝ)) (f := f) n).symm
    have hcoe :
        (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
          =ᵐ[AddCircle.haarAddCircle] f :=
      by
        simpa using (ContinuousMap.coeFn_toLp (E := ℂ) (p := (2 : ENNReal))
          (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) f)
    calc
      (∑' n : ℤ, ‖fourierCoeff f n‖ ^ (2 : ℕ))
          = ∑' n : ℤ,
              ‖fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) n‖ ^
                (2 : ℕ) := by
              exact tsum_congr hcoeffNorm
      _ = ∫ x : AddCircle (1 : ℝ),
            ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) x‖ ^ (2 : ℕ)
              ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
                simpa using htsum
      _ = (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
            ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) := by
            exact MeasureTheory.integral_congr_ae <|
              hcoe.mono (fun x hx => by
                simpa using congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) hx)
  have htsumToFinsetCoeff :
      (∑' n : ℤ, ‖fourierCoeff f n‖ ^ (2 : ℕ)) =
        Finset.sum s (fun n => ‖fourierCoeff f n‖ ^ (2 : ℕ)) := by
    refine tsum_eq_sum (s := s) ?_
    intro n hn
    simp [hOffCoeff n hn]
  refine ⟨s, hOff, ?_⟩
  calc
    (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
      ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ))))
        = (∑' n : ℤ, ‖fourierCoeff f n‖ ^ (2 : ℕ)) := hParsevalCoeff.symm
    _ = Finset.sum s (fun n => ‖fourierCoeff f n‖ ^ (2 : ℕ)) := htsumToFinsetCoeff

end

public section

namespace ContinuousMap

/-- Every continuous complex-valued function on the unit additive circle can be approximated
in sup norm, to within any strictly positive tolerance, by an element of the Fourier span. -/
lemma exists_mem_fourierSpan_norm_sub_lt
    (f : C(AddCircle (1 : ℝ), ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : C(AddCircle (1 : ℝ), ℂ),
      P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) ∧ ‖f - P‖ < ε := by
  have hf_mem_submodule_closure :
      f ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  have hf_mem_set_closure :
      f ∈ closure
        (↑(Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) ) :
          Set (C(AddCircle (1 : ℝ), ℂ))) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hf_mem_submodule_closure
  rcases Metric.mem_closure_iff.mp hf_mem_set_closure ε hε with ⟨P, hPspan, hdist⟩
  refine ⟨P, hPspan, ?_⟩
  simpa [dist_eq_norm] using hdist

/-- Every element of the Fourier span admits a finitely supported expansion in the Fourier characters. -/
private lemma eq_finsupp_sum_fourier_of_mem_span
    {P : C(AddCircle (1 : ℝ), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    ∃ c : ℤ →₀ ℂ, P = c.sum (fun n a => a • fourier (T := (1 : ℝ)) n) := by
  rcases (Finsupp.mem_span_range_iff_exists_finsupp.mp hP) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  exact hc.symm

/-- The support of a finitely supported coefficient family lies in the symmetric integer interval
whose radius is the largest absolute value of a frequency in its support. -/
private lemma fourier_support_subset_symmetric_Icc
    (c : ℤ →₀ ℂ) :
    let N : ℕ := c.support.sup Int.natAbs
    ∀ n ∈ c.support, n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  intro N n hn
  have hn_le_N_nat : Int.natAbs n ≤ N := by
    have hs : Int.natAbs n ≤ c.support.sup Int.natAbs := Finset.le_sup hn
    simpa [N] using hs
  have hAbs_le : |n| ≤ (N : ℤ) := by
    have hcast : (Int.natAbs n : ℤ) ≤ (N : ℤ) := by
      exact_mod_cast hn_le_N_nat
    calc
      |n| = (Int.natAbs n : ℤ) := Int.abs_eq_natAbs n
      _ ≤ (N : ℤ) := hcast
  have hBounds : (-(N : ℤ)) ≤ n ∧ n ≤ (N : ℤ) := (abs_le.mp hAbs_le)
  simpa [Finset.mem_Icc] using hBounds

end ContinuousMap

/-- A finitely supported sum of Fourier characters on the unit additive circle is a
trigonometric polynomial. -/
lemma isTrigonometricPolynomial_finsupp_sum_fourier
    (c : ℤ →₀ ℂ) :
    IsTrigonometricPolynomial (c.sum (fun n a => a • fourier (T := (1 : ℝ)) n)) := by
  classical
  let N : ℕ := c.support.sup Int.natAbs
  let d : ℤ → ℂ := fun n => if n ∈ c.support then c n else 0
  refine ⟨N, d, ?_⟩
  have hsupport_subset : c.support ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro n hn
    have hs := ContinuousMap.fourier_support_subset_symmetric_Icc c
    simpa [N] using hs n hn
  have hsum_support_eq_Icc :
      (∑ n ∈ c.support, d n • fourier (T := (1 : ℝ)) n) =
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), d n • fourier (T := (1 : ℝ)) n) := by
    refine Finset.sum_subset hsupport_subset ?_
    intro n hnIcc hnNotMem
    by_cases hcn : c n = 0
    · have hz : d n = 0 := by
        simp [d, hcn]
      rw [hz]
      exact zero_smul ℂ (fourier (T := (1 : ℝ)) n)
    · exfalso
      exact hnNotMem (Finsupp.mem_support_iff.mpr hcn)
  have hsum_finsupp_eq_support :
      c.sum (fun n a => a • fourier (T := (1 : ℝ)) n) =
        (∑ n ∈ c.support, d n • fourier (T := (1 : ℝ)) n) := by
    calc
      c.sum (fun n a => a • fourier (T := (1 : ℝ)) n)
          = ∑ n ∈ c.support, c n • fourier (T := (1 : ℝ)) n := by
              simp [Finsupp.sum]
      _ = ∑ n ∈ c.support, d n • fourier (T := (1 : ℝ)) n := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            by_cases hcn : c n = 0
            · have hnnot : n ∉ c.support := Finsupp.notMem_support_iff.mpr hcn
              exact (hnnot hn).elim
            · simp [d, hcn]
  calc
    c.sum (fun n a => a • fourier (T := (1 : ℝ)) n)
        = ∑ n ∈ c.support, d n • fourier (T := (1 : ℝ)) n := hsum_finsupp_eq_support
    _ = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), d n • fourier (T := (1 : ℝ)) n := hsum_support_eq_Icc

namespace ContinuousMap

/-- For every continuous complex-valued function on the unit additive circle and every positive
tolerance `ε`, there is a trigonometric polynomial within sup-norm distance at most `ε`. -/
theorem exists_trigonometricPolynomial_norm_sub_le
    (f : C(AddCircle (1 : ℝ), ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : C(AddCircle (1 : ℝ), ℂ),
      IsTrigonometricPolynomial P ∧ ‖f - P‖ ≤ ε := by
  rcases exists_mem_fourierSpan_norm_sub_lt f ε hε with ⟨P, hPspan, hPdist⟩
  rcases eq_finsupp_sum_fourier_of_mem_span hPspan with ⟨c, rfl⟩
  refine ⟨c.sum (fun n a => a • fourier (T := (1 : ℝ)) n),
    isTrigonometricPolynomial_finsupp_sum_fourier c, ?_⟩
  exact le_of_lt hPdist

/-- The Fourier coefficient of a continuous function on the unit additive circle is the integral
over `[0, 1]` of the function times the opposite-frequency character. -/
lemma integral_Icc_mul_fourier_neg_eq_fourierCoeff
    (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    (∫ y in Set.Icc (0 : ℝ) 1,
      f (y : AddCircle (1 : ℝ)) * fourier (T := (1 : ℝ)) (-n) (y : AddCircle (1 : ℝ)))
      = fourierCoeff f n := by
  calc
    (∫ y in Set.Icc (0 : ℝ) 1,
        f (y : AddCircle (1 : ℝ)) * fourier (T := (1 : ℝ)) (-n) (y : AddCircle (1 : ℝ)))
        = ∫ y in Set.Ioc (0 : ℝ) 1,
            f (y : AddCircle (1 : ℝ)) * fourier (T := (1 : ℝ)) (-n) (y : AddCircle (1 : ℝ)) := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    _ = ∫ y : AddCircle (1 : ℝ), f y * fourier (T := (1 : ℝ)) (-n) y := by
          simpa using (AddCircle.integral_preimage 1 0
            (fun z : AddCircle (1 : ℝ) => f z * fourier (T := (1 : ℝ)) (-n) z))
    _ = ∫ y : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) (-n) y • f y := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with y
          simp [smul_eq_mul, mul_comm]
    _ = fourierCoeff f n := by
          simp [fourierCoeff,
            AddCircle.volume_eq_smul_haarAddCircle]

end ContinuousMap

namespace AddCircle

/-- A Fourier character at a difference factors as the character at the first point times
the opposite-frequency character at the second point. -/
lemma fourier_sub_apply
    {T : ℝ} (n : ℤ) (x y : AddCircle T) :
    fourier (T := T) n (x - y) = fourier (T := T) n x * fourier (T := T) (-n) y := by
  simp [fourier_apply, sub_eq_add_neg, AddCircle.toCircle_add]

end AddCircle

end
