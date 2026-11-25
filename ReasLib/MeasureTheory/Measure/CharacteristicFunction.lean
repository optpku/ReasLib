module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import ReasLib.Analysis.Fourier.PositiveDefinite
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

public section

open Filter
open scoped Topology

namespace MeasureTheory.Measure

/-- Equality in the characteristic-function norm bound forces the real
Fourier kernel to be almost surely constant. -/
private lemma ae_innerProbChar_eq_charFun_of_norm_eq_one
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (u : ℝ)
    (hu : ‖charFun μ u‖ = 1) :
    ∀ᵐ x ∂μ, BoundedContinuousFunction.innerProbChar u x = charFun μ u := by
  have hnorm : ∀ᵐ x ∂μ, ‖BoundedContinuousFunction.innerProbChar u x‖ ≤ (1 : ℝ) := by
    -- The real Fourier kernel always has unit norm.
    filter_upwards [] with x
    rw [BoundedContinuousFunction.innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const
      (μ := μ) (f := BoundedContinuousFunction.innerProbChar u) (C := (1 : ℝ)) hnorm with
      hconst | hlt
  · -- In the equality case, the average is exactly the characteristic function.
    simpa [Filter.EventuallyEq, Function.const, average_eq_integral,
      charFun_eq_integral_innerProbChar] using hconst
  · -- The strict inequality branch contradicts `‖charFun μ u‖ = 1`.
    have hnormIntegral : ‖∫ x, BoundedContinuousFunction.innerProbChar u x ∂μ‖ = 1 := by
      rw [← charFun_eq_integral_innerProbChar, hu]
    have hge :
        μ.real Set.univ * (1 : ℝ) ≤ ‖∫ x, BoundedContinuousFunction.innerProbChar u x ∂μ‖ := by
      rw [hnormIntegral]
      simp
    exact False.elim (not_lt_of_ge hge hlt)

/-- Equal complex phases on the real line differ by an integral multiple
of `2π`. -/
private lemma exists_int_sub_mul_eq_of_exp_eq_exp {x y u : ℝ}
    (hxy : Complex.exp (x * u * Complex.I) = Complex.exp (y * u * Complex.I)) :
    ∃ z : ℤ, (x - y) * u = (2 * Real.pi : ℝ) * z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp hxy
  -- Comparing imaginary parts recovers the real phase gap.
  have hzIm := congrArg Complex.im hz
  have hphase : x * u = y * u + (2 * Real.pi : ℝ) * z := by
    simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hzIm
  refine ⟨z, ?_⟩
  calc
    (x - y) * u = x * u - y * u := by ring
    _ = (y * u + (2 * Real.pi : ℝ) * z) - y * u := by rw [hphase]
    _ = (2 * Real.pi : ℝ) * z := by ring

/-- A nonzero real cannot have phase `1` along a nonzero frequency
sequence with `|t n| → 0`. -/
private lemma eq_zero_of_exp_mul_I_eq_one_along_zero
    {t : ℕ → ℝ}
    (ht_zero : Tendsto (fun n ↦ |t n|) atTop (𝓝 0))
    (ht_nonzero : ∀ n, t n ≠ 0)
    {b : ℝ}
    (hb : ∀ n, Complex.exp (b * t n * Complex.I) = 1) :
    b = 0 := by
  by_contra hb0
  have hb_abs_pos : 0 < |b| := abs_pos.mpr hb0
  have hsmall : ∀ᶠ n in atTop, |t n| < (2 * Real.pi) / |b| :=
    ht_zero (Iio_mem_nhds <| by positivity)
  rcases mem_atTop_sets.mp hsmall with ⟨N, hN⟩
  obtain ⟨z, hz⟩ := exists_int_sub_mul_eq_of_exp_eq_exp
    (x := b) (y := 0) (u := t N) (by simpa using hb N)
  have hz_zero : z = 0 := by
    by_contra hz_ne
    have hz_cast : (1 : ℝ) ≤ |(z : ℝ)| := by
      exact_mod_cast Int.one_le_abs hz_ne
    have hz_lower : (2 * Real.pi : ℝ) ≤ |((2 * Real.pi : ℝ) * z)| := by
      calc
        (2 * Real.pi : ℝ) = (2 * Real.pi : ℝ) * 1 := by ring
        _ ≤ (2 * Real.pi : ℝ) * |(z : ℝ)| := by
          exact mul_le_mul_of_nonneg_left hz_cast Real.two_pi_pos.le
        _ = |((2 * Real.pi : ℝ) * z)| := by
          rw [abs_mul, abs_of_pos Real.two_pi_pos]
    have hz_upper : |((2 * Real.pi : ℝ) * z)| < 2 * Real.pi := by
      have hsmallN : |t N| < (2 * Real.pi) / |b| := hN N le_rfl
      calc
        |((2 * Real.pi : ℝ) * z)| = |(b - 0) * t N| := by rw [← hz]
        _ = |b * t N| := by simp
        _ = |b| * |t N| := by rw [abs_mul]
        _ < |b| * ((2 * Real.pi) / |b|) := mul_lt_mul_of_pos_left hsmallN hb_abs_pos
        _ = 2 * Real.pi := by
          field_simp [hb_abs_pos.ne']
    exact (not_lt_of_ge hz_lower hz_upper).elim
  have hbt : b * t N = 0 := by
    simpa [hz_zero] using hz
  have htN_zero : t N = 0 := (mul_eq_zero.mp hbt).resolve_left hb0
  exact ht_nonzero N htN_zero

/-- A probability law with full mass on a singleton is the corresponding
Dirac measure. -/
private lemma eq_diracMeasure_of_measure_singleton_eq_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {x : ℝ} (hx : μ ({x} : Set ℝ) = 1) :
    μ = Measure.dirac x := by
  have hae : ∀ᵐ y ∂μ, y ∈ ({x} : Set ℝ) :=
    (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).2 hx
  -- Restricting to the singleton turns the law into the corresponding Dirac mass.
  calc
    μ = μ.restrict ({x} : Set ℝ) := (Measure.restrict_eq_self_of_ae_mem hae).symm
    _ = μ ({x} : Set ℝ) • Measure.dirac x := Measure.restrict_singleton μ x
    _ = Measure.dirac x := by rw [hx, one_smul]

/-- If the characteristic function has modulus `1` along a nonzero
sequence of frequencies tending to `0`, then the law is a Dirac mass. -/
theorem eq_dirac_of_norm_charFun_eq_one_along_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℕ → ℝ}
    (_ht_antitone : Antitone fun n ↦ |t n|)
    (ht_zero : Tendsto (fun n ↦ |t n|) atTop (𝓝 0))
    (ht_nonzero : ∀ n, t n ≠ 0)
    (hφ_unit : ∀ n, ‖charFun μ (t n)‖ = 1) :
    ∃ b : ℝ, μ = Measure.dirac b := by
  classical
  let S : Set ℝ := {x | ∀ n, BoundedContinuousFunction.innerProbChar (t n) x = charFun μ (t n)}
  have hSae : ∀ᵐ x ∂μ, x ∈ S := by
    -- Intersect the a.e. constancy statements for the whole frequency sequence.
    change ∀ᵐ x ∂μ, ∀ n : ℕ, BoundedContinuousFunction.innerProbChar (t n) x = charFun μ (t n)
    exact ae_all_iff.2 fun n ↦ ae_innerProbChar_eq_charFun_of_norm_eq_one (u := t n) (hφ_unit n)
  have hSmeas : MeasurableSet S := by
    -- The common phase-agreement set is a countable intersection of closed equalizer sets.
    have hS_eq : S = ⋂ n : ℕ, {x | BoundedContinuousFunction.innerProbChar (t n) x =
        charFun μ (t n)} := by
      ext x
      simp [S]
    rw [hS_eq]
    refine MeasurableSet.iInter fun n : ℕ ↦ ?_
    exact (isClosed_eq (BoundedContinuousFunction.innerProbChar (t n)).continuous
      continuous_const).measurableSet
  have hSprob : μ S = 1 := (mem_ae_iff_prob_eq_one hSmeas).mp hSae
  have hSnonempty : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    simp [hEmpty] at hSprob
  obtain ⟨b, hbS⟩ := hSnonempty
  have hsingleton_ae : ∀ᵐ x ∂μ, x ∈ ({b} : Set ℝ) := by
    -- Any two points in the phase-agreement set must coincide by the small-frequency rigidity.
    refine hSae.mono fun x hxS ↦ ?_
    apply Set.mem_singleton_iff.mpr
    have hxb : x - b = 0 := by
      apply eq_zero_of_exp_mul_I_eq_one_along_zero (t := t) ht_zero ht_nonzero
      intro n
      have hxy : Complex.exp (x * t n * Complex.I) = Complex.exp (b * t n * Complex.I) := by
        simpa [BoundedContinuousFunction.innerProbChar_apply, Real.inner_apply, mul_assoc,
          mul_left_comm, mul_comm] using (hxS n).trans (hbS n).symm
      have hphase := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp hxy
      simpa only [Complex.ofReal_mul, Complex.ofReal_sub, sub_mul] using hphase
    exact sub_eq_zero.mp hxb
  have hbprob : μ ({b} : Set ℝ) = 1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_singleton b)).mp hsingleton_ae
  exact ⟨b, eq_diracMeasure_of_measure_singleton_eq_one hbprob⟩

end MeasureTheory.Measure

open scoped BigOperators ComplexOrder

namespace BoundedContinuousFunction

/-- At each point of Euclidean space, the quadratic sum of the character difference kernel
is the conjugate of the phase sum at the negative frequencies times that phase sum. -/
lemma innerProbChar_quadraticSum_eq_star_mul_self {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin d))
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℂ) :
    ∑ i, ∑ j, star (c i) * innerProbChar (t i - t j) x * c j =
      star (∑ i, c i * innerProbChar (-t i) x) * (∑ j, c j * innerProbChar (-t j) x) := by
  -- Proof comment: expand the product of the two phase sums and identify each kernel entry with
  -- the product of a conjugate phase and a phase.
  symm
  calc
    star (∑ i, c i * innerProbChar (-t i) x) * (∑ j, c j * innerProbChar (-t j) x)
        = ∑ i, ∑ j, star (c i * innerProbChar (-t i) x) * (c j * innerProbChar (-t j) x) := by
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, star (c i) * innerProbChar (t i - t j) x * c j := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hstarExp :
              star (Complex.exp (↑(inner ℝ x (-t i)) * Complex.I)) =
                Complex.exp (↑(inner ℝ x (t i)) * Complex.I) := by
            simpa using (Complex.exp_conj (↑(inner ℝ x (-t i)) * Complex.I)).symm
          have hphase :
              star (innerProbChar (-t i) x) * innerProbChar (-t j) x =
                innerProbChar (t i - t j) x := by
            rw [innerProbChar_apply, innerProbChar_apply, innerProbChar_apply, hstarExp]
            rw [← Complex.exp_add]
            congr 1
            rw [sub_eq_add_neg, inner_add_right]
            rw [← add_mul]
            simp
          calc
            star (c i * innerProbChar (-t i) x) * (c j * innerProbChar (-t j) x)
                = (star (c i) * star (innerProbChar (-t i) x)) *
                    (c j * innerProbChar (-t j) x) := by
                    simp [star_mul, mul_left_comm, mul_comm]
            _ = star (c i) * (star (innerProbChar (-t i) x) * innerProbChar (-t j) x) * c j := by
                  ring
            _ = star (c i) * innerProbChar (t i - t j) x * c j := by
                  simpa [mul_assoc] using congrArg (fun z : ℂ ↦ star (c i) * z * c j) hphase

end BoundedContinuousFunction

namespace MeasureTheory

open BoundedContinuousFunction

/-- Every finite quadratic sum of the characteristic-function difference kernel of a finite
measure on Euclidean space is nonnegative in the complex order. It is the integral of the
pointwise squared norm of the coefficient-weighted phase sum at the negative frequencies. -/
lemma charFun_quadraticSum_nonneg {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * charFun μ (t i - t j) * c j := by
  let integrand : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ ∑ i, ∑ j, star (c i) * innerProbChar (t i - t j) x * c j
  have hterm :
      ∀ i j,
        Integrable (fun x ↦ star (c i) * innerProbChar (t i - t j) x * c j) μ := by
    intro i j
    -- Proof comment: each kernel summand is a bounded continuous character multiplied by constants.
    simpa [mul_assoc] using
      (((integrable μ (innerProbChar (t i - t j))).const_mul (star (c i))).mul_const (c j))
  have hkernel :
      ∑ i, ∑ j, star (c i) * charFun μ (t i - t j) * c j = ∫ x, integrand x ∂μ := by
    -- Proof comment: rewrite each characteristic-function entry as a bounded-character integral and
    -- exchange the finite sums with the integral.
    have hinnerSum :
        ∀ i : Fin n,
          Integrable (fun x ↦ ∑ j, star (c i) * innerProbChar (t i - t j) x * c j) μ := by
      intro i
      exact integrable_finsetSum _ (fun j _ ↦ hterm i j)
    calc
      ∑ i, ∑ j, star (c i) * charFun μ (t i - t j) * c j
          = ∑ i, ∑ j, ∫ x, star (c i) * innerProbChar (t i - t j) x * c j ∂μ := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              have hleft :
                  star (c i) * ∫ x, innerProbChar (t i - t j) x ∂μ =
                    ∫ x, star (c i) * innerProbChar (t i - t j) x ∂μ := by
                simpa using
                  (integral_const_mul (star (c i))
                    (fun x ↦ innerProbChar (t i - t j) x)).symm
              have hright :
                  (∫ x, star (c i) * innerProbChar (t i - t j) x ∂μ) * c j =
                    ∫ x, star (c i) * innerProbChar (t i - t j) x * c j ∂μ := by
                simpa [mul_assoc] using
                  (integral_mul_const (c j)
                    (fun x ↦ star (c i) * innerProbChar (t i - t j) x)).symm
              calc
                star (c i) * charFun μ (t i - t j) * c j
                    = (star (c i) * ∫ x, innerProbChar (t i - t j) x ∂μ) * c j := by
                        rw [charFun_eq_integral_innerProbChar]
                _ = (∫ x, star (c i) * innerProbChar (t i - t j) x ∂μ) * c j := by
                      rw [hleft]
                _ = ∫ x, star (c i) * innerProbChar (t i - t j) x * c j ∂μ := by
                      rw [hright]
      _ = ∑ i, ∫ x, ∑ j, star (c i) * innerProbChar (t i - t j) x * c j ∂μ := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            symm
            exact integral_finsetSum _ (fun j _ ↦ hterm i j)
      _ = ∫ x, integrand x ∂μ := by
            symm
            simp only [integrand]
            exact integral_finsetSum _ (fun i _ ↦ hinnerSum i)
  have hnonneg : 0 ≤ ∫ x, integrand x ∂μ := by
    -- Proof comment: the integrand is the pointwise square `star z * z`, hence nonnegative.
    refine integral_nonneg ?_
    intro x
    simp only [integrand]
    rw [innerProbChar_quadraticSum_eq_star_mul_self]
    simpa using star_mul_self_nonneg (∑ i, c i * innerProbChar (-t i) x)
  rw [hkernel]
  exact hnonneg

/-- The characteristic function of a finite measure on Euclidean space is positive
semidefinite, meaning that all of its finite difference-kernel matrices are positive semidefinite. -/
theorem charFun_isPositiveSemidefiniteFunction_of_isFiniteMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    IsPositiveSemidefiniteFunction (charFun μ) := by
  -- Apply the quadratic-sum criterion and use the nonnegative integral for each sum.
  rw [isPositiveSemidefiniteFunction_iff_quadratic_sum_nonneg]
  intro n t c
  exact charFun_quadraticSum_nonneg μ t c

/-- Every finite difference-kernel matrix of the characteristic function of a finite measure
on Euclidean space is positive semidefinite. -/
theorem charFun_posSemidef {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (t : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ charFun μ (t i - t j)).PosSemidef := by
  simpa [IsPositiveSemidefiniteFunction] using
    charFun_isPositiveSemidefiniteFunction_of_isFiniteMeasure μ n t

end MeasureTheory
