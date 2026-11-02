module

public import ReasLib.MeasureTheory.Integral.FundamentalTheorem
public import ReasLib.MeasureTheory.Integral.ChangeOfVariables
public import ReasLib.Analysis.SpecialFunctions.LogIntegrability
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open MeasureTheory
open scoped Topology

@[expose] public section Chap05
section Section03

/- Theorem 5.3.1 (Fundamental theorem of calculus, first form). If `F` is
continuous on `[a, b]`, differentiable on `(a, b)` with derivative `f`, and
`f` is interval integrable on `[a, b]`, then `∫_{a}^{b} f = F b - F a`. -/
#check (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le :
    ∀ {a b : ℝ} {F f : ℝ → ℝ}, a ≤ b →
      ContinuousOn F (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x) →
      IntervalIntegrable f volume a b → ∫ x in a..b, f x = F b - F a)

/-- Example 5.3.2: By the fundamental theorem of calculus,
`∫_0^1 x^2 \\, dx = 1 / 3` using the antiderivative `x ↦ x^3 / 3`. -/
lemma integral_square_unit_interval :
    ∫ x in (0 : ℝ)..1, x^2 = (1 : ℝ) / 3 := by
  norm_num [integral_pow]

/- Theorem 5.3.3 (Fundamental theorem of calculus, second form). The primitive
of an interval-integrable function is continuous on the interval, and its derivative
at every interior continuity point equals the integrand. -/
#check (intervalIntegral.continuousOn_primitive_and_hasDerivAt :
    ∀ {a b : ℝ} {f : ℝ → ℝ}, IntervalIntegrable f volume a b →
      ContinuousOn (fun x => ∫ t in a..x, f t) (Set.Icc a b) ∧
        ∀ {c}, c ∈ Set.Ioo a b → ContinuousAt f c →
          HasDerivAt (fun x => ∫ t in a..x, f t) (f c) c)

/- Theorem 5.3.5 (Change of variables). A continuously differentiable map
from `[a,b]` into `[c,d]` transforms the integral of a continuous function by
multiplication with its ordinary derivative. -/
#check (intervalIntegral.integral_comp_mul_deriv_of_contDiffOn_Icc :
    ∀ {a b c d : ℝ} {f g : ℝ → ℝ}, a ≤ b →
      ContDiffOn ℝ 1 g (Set.Icc a b) → ContinuousOn f (Set.Icc c d) →
      Set.MapsTo g (Set.Icc a b) (Set.Icc c d) →
      ∫ x in a..b, f (g x) * deriv g x = ∫ s in g a..g b, f s)

/-- Example 5.3.6: Using the substitution `g(x) = x^2` and that the derivative of `sin` is `cos`,
`∫_0^{√π} x * cos (x^2) = 0`. -/
lemma integral_mul_cos_square_root_pi :
    ∫ x in (0 : ℝ)..Real.sqrt Real.pi, x * Real.cos (x^2) = 0 := by
  have hab : (0 : ℝ) ≤ Real.sqrt Real.pi := by
    exact Real.sqrt_nonneg _
  have hg_diff :
      ContDiffOn ℝ 1 (fun x : ℝ => x^2) (Set.Icc (0 : ℝ) (Real.sqrt Real.pi)) := by
    simpa using
      ((contDiff_id : ContDiff ℝ 1 (fun x : ℝ => x)).pow 2).contDiffOn
  have hf_cont :
      ContinuousOn (fun s : ℝ => Real.cos s / 2) (Set.Icc (0 : ℝ) Real.pi) := by
    simpa using ((Real.continuous_cos.div_const (2 : ℝ)).continuousOn)
  have hg_maps :
      Set.MapsTo (fun x : ℝ => x^2) (Set.Icc (0 : ℝ) (Real.sqrt Real.pi))
        (Set.Icc (0 : ℝ) Real.pi) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hxle : x ≤ Real.sqrt Real.pi := hx.2
    have hpi0 : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    have hx2le : x^2 ≤ (Real.sqrt Real.pi)^2 := by
      have hsqrt0 : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
      have hx2le' : x * x ≤ Real.sqrt Real.pi * Real.sqrt Real.pi :=
        mul_le_mul hxle hxle hx0 hsqrt0
      simpa [pow_two] using hx2le'
    have hx2le_pi : x^2 ≤ Real.pi := by
      have hsq : (Real.sqrt Real.pi)^2 = Real.pi := by
        simpa using (Real.sq_sqrt (hpi0))
      simpa [hsq] using hx2le
    exact ⟨sq_nonneg x, hx2le_pi⟩
  have hderiv : ∀ x : ℝ, deriv (fun x : ℝ => x^2) x = 2 * x := by
    intro x
    simp
  have hfun :
      (fun x : ℝ => (Real.cos (x^2) / 2) * deriv (fun x : ℝ => x^2) x) =
        fun x => x * Real.cos (x^2) := by
    funext x
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    calc
      (Real.cos (x^2) / 2) * deriv (fun x : ℝ => x^2) x
          = (Real.cos (x^2) / 2) * (2 * x) := by simp [hderiv x]
      _ = Real.cos (x^2) * x := by
            field_simp [htwo, mul_comm, mul_left_comm, mul_assoc]
      _ = x * Real.cos (x^2) := by ring
  have hchange :
      ∫ x in (0 : ℝ)..Real.sqrt Real.pi, x * Real.cos (x^2) =
        ∫ s in (0 : ℝ)..Real.pi, Real.cos s / 2 := by
    have h :=
      intervalIntegral.integral_comp_mul_deriv_of_contDiffOn_Icc (a := 0) (b := Real.sqrt Real.pi)
        (c := 0) (d := Real.pi) (f := fun s : ℝ => Real.cos s / 2)
        (g := fun x : ℝ => x^2) hab hg_diff hf_cont hg_maps
    have hpi0 : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    have hzero : (fun x : ℝ => x^2) 0 = 0 := by norm_num
    have hsq : (fun x : ℝ => x^2) (Real.sqrt Real.pi) = Real.pi := by
      simpa using (Real.sq_sqrt (hpi0))
    dsimp only at hzero hsq
    rw [hzero, hsq] at h
    have hcongr :
        ∀ᵐ x : ℝ,
          x ∈ Set.uIoc (0 : ℝ) (Real.sqrt Real.pi) →
            x * Real.cos (x^2) =
              (Real.cos (x^2) / 2) * deriv (fun x : ℝ => x^2) x := by
      refine ae_of_all (μ := volume) ?_
      intro x _
      simpa using (congrArg (fun f => f x) hfun).symm
    calc
      ∫ x in (0 : ℝ)..Real.sqrt Real.pi, x * Real.cos (x^2) =
          ∫ x in (0 : ℝ)..Real.sqrt Real.pi,
            (Real.cos (x^2) / 2) * deriv (fun x : ℝ => x^2) x := by
            exact intervalIntegral.integral_congr_ae hcongr
      _ = ∫ s in (0 : ℝ)..Real.pi, Real.cos s / 2 := h
  have hcos_int : ∫ s in (0 : ℝ)..Real.pi, Real.cos s / 2 = 0 := by
    have hcont :
        ContinuousOn (fun s : ℝ => Real.sin s / 2) (Set.Icc (0 : ℝ) Real.pi) := by
      simpa using ((Real.continuous_sin.div_const (2 : ℝ)).continuousOn)
    have hderiv2 :
        ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi,
          HasDerivAt (fun s : ℝ => Real.sin s / 2) (Real.cos s / 2) s := by
      intro s _
      simpa using (Real.hasDerivAt_sin s).div_const (2 : ℝ)
    have hcos_int' :
        IntervalIntegrable (fun s : ℝ => Real.cos s / 2) volume (0 : ℝ) Real.pi := by
      simp [div_eq_mul_inv]
    have h :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := Real.pi)
        (f := fun s : ℝ => Real.sin s / 2) (f' := fun s : ℝ => Real.cos s / 2)
        (le_of_lt Real.pi_pos) hcont hderiv2 hcos_int'
    calc
      ∫ s in (0 : ℝ)..Real.pi, Real.cos s / 2 =
          Real.sin Real.pi / 2 - Real.sin 0 / 2 := h
      _ = 0 := by simp [Real.sin_pi, Real.sin_zero]
  calc
    ∫ x in (0 : ℝ)..Real.sqrt Real.pi, x * Real.cos (x^2) =
        ∫ s in (0 : ℝ)..Real.pi, Real.cos s / 2 := hchange
    _ = 0 := hcos_int

/- Example 5.3.7: The substitution `g x = log |x|` across zero does not
satisfy the change-of-variables hypotheses. Comparison with the reciprocal,
rather than unboundedness alone, proves nonintegrability of `log |x| / x`.
Lean's totalized integral remains defined even for a nonintegrable function. -/
#check (MeasureTheory.not_integrableOn_log_abs_div_id_Icc
    (a := -1) (b := 1) (by norm_num) (by norm_num) :
    ¬ MeasureTheory.IntegrableOn (fun x : ℝ => Real.log (|x|) / x) (Set.Icc (-1 : ℝ) 1))

end Section03
end Chap05
