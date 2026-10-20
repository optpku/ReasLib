module

public import ReasLib.Analysis.Fourier.AddCircle
public import Mathlib.Order.Filter.AtTopBot.Interval
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Continuity

@[expose] public section
section Chap05
section Section05

/- Helper for Theorem 5.5.1: the Fourier series of `f` viewed in `L²` has the
expected coefficient formula and sums to `toLp f`.
Source declaration: `helperForTheorem_5_5_1_hasSum_fourier_series_toLp`. -/
#check (ContinuousMap.hasSum_fourier_series_toLp :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ)),
    HasSum
      (fun n : ℤ => (fourierCoeff f n) • (fourierLp (T := (1 : ℝ)) (p := 2) n))
      (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f))

/- Helper for Theorem 5.5.1: symmetric integer windows `[-N, N]` tend to
`atTop` in `Finset ℤ`.
Source declaration: `helperForTheorem_5_5_1_tendsto_symmetricIntegerWindows`. -/
#check (Finset.tendsto_Icc_neg :
    Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ))
      Filter.atTop Filter.atTop)

/- Helper for Theorem 5.5.1: symmetric Fourier partial sums converge to
`toLp f` in `L²`.
Source declaration: `helperForTheorem_5_5_1_tendsto_partialSums_in_Lp`. -/
#check (ContinuousMap.tendsto_symmetric_fourier_sums_toLp :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ)),
    Filter.Tendsto
      (fun N : ℕ =>
        Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun n => (fourierCoeff f n) • (fourierLp (T := (1 : ℝ)) (p := 2) n)))
      Filter.atTop
      (nhds (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)))

/- Helper for Theorem 5.5.1: the `L²` norm of the Fourier approximation error
tends to `0`.
Source declaration: `helperForTheorem_5_5_1_normError_tendsto_zero`. -/
#check (ContinuousMap.tendsto_norm_sub_symmetric_fourier_sums_toLp :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ)),
    Filter.Tendsto
      (fun N : ℕ =>
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) -
          (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourierLp (T := (1 : ℝ)) (p := 2) n)))‖)
      Filter.atTop (nhds (0 : ℝ)))

/- Theorem 5.5.1 (Fourier theorem): for every `f ∈ C(ℝ/ℤ; ℂ)`, the symmetric
Fourier partial sums `∑_{n=-N}^{N} \hat f(n) e_n` converge to `f` in the `L²`
metric, i.e. `lim_{N→∞} ‖f - ∑_{n=-N}^{N} \hat f(n)e_n‖₂ = 0`.
Source declaration: `fourier_series_tendsto_in_L2`. -/
#check (ContinuousMap.tendsto_norm_sub_symmetric_fourier_sums_toLp :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ)),
    Filter.Tendsto
      (fun N : ℕ =>
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) -
          (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourierLp (T := (1 : ℝ)) (p := 2) n)))‖)
      Filter.atTop (nhds (0 : ℝ)))

section
variable (f : C(AddCircle (1 : ℝ), ℂ))

/- Helper for Theorem 5.5.3: absolute summability of Fourier coefficients
implies summability of the coefficients themselves.
Source declaration: `helperForTheorem_5_5_3_summable_fourierCoeff`. -/
#check (Summable.of_norm :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖) →
    Summable (fun n : ℤ => fourierCoeff f n))

end

/- Helper for Theorem 5.5.3: summable Fourier coefficients force symmetric
Fourier partial sums to converge to `f` in `C(ℝ/ℤ; ℂ)`.
Source declaration: `helperForTheorem_5_5_3_tendsto_symmetricPartialSums`. -/
#check (ContinuousMap.tendsto_symmetric_fourier_sums_of_summable :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ))
    (_ : Summable (fun n : ℤ => fourierCoeff f n)),
    Filter.Tendsto
      (fun N : ℕ =>
        Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun n => (fourierCoeff f n) • (fourier (T := (1 : ℝ)) n)))
      Filter.atTop
      (nhds f))

section
variable (f : C(AddCircle (1 : ℝ), ℂ))

/- Helper for Theorem 5.5.3: convergence of symmetric partial sums to `f`
implies convergence of the sup-norm error to `0`.
The forward implication gives the original conditional norm-error result:
`norm_sub_rev` identifies the displayed norm with the original `‖f - partialSum‖`.
Source declaration: `helperForTheorem_5_5_3_normError_tendsto_zero`. -/
#check (tendsto_iff_norm_sub_tendsto_zero :
    Filter.Tendsto
      (fun N : ℕ =>
        Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun n => (fourierCoeff f n) • (fourier (T := (1 : ℝ)) n)))
      Filter.atTop (nhds f) ↔
    Filter.Tendsto
      (fun N : ℕ =>
        ‖(Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun n => (fourierCoeff f n) • (fourier (T := (1 : ℝ)) n))) - f‖)
      Filter.atTop (nhds (0 : ℝ)))

end

/- Theorem 5.5.3: let `f ∈ C(ℝ/ℤ; ℂ)`. If `∑_{n∈ℤ} ‖\hat f(n)‖` converges,
then the symmetric Fourier partial sums `∑_{n=-N}^{N} \hat f(n)e_n` converge
uniformly to `f`, i.e. `lim_{N→∞} ‖f - ∑_{n=-N}^{N} \hat f(n)e_n‖∞ = 0`
(with `‖·‖` the sup norm on `C(ℝ/ℤ; ℂ)`).
Source declaration: `fourier_series_tendsto_uniform_of_summable_fourierCoefficients`. -/
#check (ContinuousMap.tendsto_norm_sub_symmetric_fourier_sums_of_summable_norm :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ))
    (_ : Summable (fun n : ℤ => ‖fourierCoeff f n‖)),
    Filter.Tendsto
      (fun N : ℕ =>
        ‖f -
          (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
            (fun n => (fourierCoeff f n) • (fourier (T := (1 : ℝ)) n)))‖)
      Filter.atTop (nhds (0 : ℝ)))

/- Helper for Theorem 5.5.4: Parseval's `HasSum` identity for `toLp f`, with
Fourier coefficients rewritten in terms of the original continuous map `f`.
Source declaration: `helperForTheorem_5_5_4_hasSum_sq_fourierCoeff_toLp`. -/
#check (ContinuousMap.hasSum_sq_fourierCoeff_toLp :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ)),
    HasSum
      (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2)
      (∫ t : AddCircle (1 : ℝ),
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) t‖ ^ 2
          ∂AddCircle.haarAddCircle))

section
variable (f : C(AddCircle (1 : ℝ), ℂ))

/- Helper for Theorem 5.5.4: for `toLp f`, the square of the `L²` norm equals
the integral of the pointwise squared norm.
Source declaration: `helperForTheorem_5_5_4_normSq_toLp_eq_integral_normSq`. -/
#check (MeasureTheory.L2.norm_sq_eq_integral_norm_sq
    (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) :
    ‖ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f‖ ^ 2 =
      ∫ t : AddCircle (1 : ℝ),
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) t‖ ^ 2
          ∂AddCircle.haarAddCircle)

end

/- Helper for Theorem 5.5.4: the Parseval `tsum` identity for continuous maps
on `AddCircle 1`.
Source declaration: `helperForTheorem_5_5_4_tsum_sq_fourierCoeff_eq_normSq`. -/
#check (ContinuousMap.tsum_sq_fourierCoeff_eq_norm_sq_toLp :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ)),
    (∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2) =
      ‖ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f‖ ^ 2)

/- Helper for Theorem 5.5.4: summability of squared Fourier coefficients for
continuous maps on `AddCircle 1`.
Source declaration: `helperForTheorem_5_5_4_summable_sq_fourierCoeff`. -/
#check (ContinuousMap.summable_sq_fourierCoeff :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ)),
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2))

/- Theorem 5.5.4 (Plancherel / Parseval): for any `f ∈ C(ℝ/ℤ; ℂ)`, the series
`∑_{n∈ℤ} |\hat f(n)|^2` converges and the `L²` norm identity
`‖f‖₂^2 = ∑_{n=-∞}^{∞} |\hat f(n)|^2` holds.
Source declaration: `continuousMap_norm_sq_eq_tsum_sq_fourierCoeff`. -/
#check (ContinuousMap.norm_sq_toLp_eq_tsum_sq_fourierCoeff :
    ∀ (f : C(AddCircle (1 : ℝ), ℂ)),
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) ∧
      ‖ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f‖ ^ 2 =
        ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2)

end Section05
end Chap05
end
