/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReasLib.MeasureTheory.Function.LpSeminorm
import Mathlib.Tactic.Linarith

/-!
# Inner products and norms of square-integrable functions

The real `L²` inner product is the integral of the pointwise product.
The squared `L²` norm is the integral of the pointwise square for real
functions and of the squared pointwise norm for complex functions.
These identities give formulas for the distance between classes in terms
of their representatives and for the seminorm of a representative.

The integral of the pointwise product also defines a positive semidefinite
bracket on the submodule of square-integrable real functions. For
Hilbert-valued functions on `[0, T]`, the module gives the corresponding
inner product formula using restricted Lebesgue measure.
-/

@[expose] public section

namespace MeasureTheory.L2

open scoped MeasureTheory InnerProductSpace

/-- The square of the norm of a complex-valued L² function equals the integral
of its pointwise squared norm. -/
theorem norm_sq_eq_integral_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (g : MeasureTheory.Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hinner :=
    congr_arg RCLike.re (MeasureTheory.L2.inner_def (𝕜 := ℂ) g g)
  rw [← integral_re] at hinner
  · simpa only [← norm_sq_eq_re_inner] using hinner
  · exact MeasureTheory.L2.integrable_inner g g

/-- The canonical inner product of two real-valued L² functions is the integral of
their pointwise product. -/
theorem inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α →₂[μ] ℝ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [RCLike.inner_apply', RCLike.conj_to_real]

/-- Over any measure `μ`, the norm of a real-valued L² function is the square root
of the integral of its pointwise square. -/
theorem norm_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α →₂[μ] ℝ) : ‖f‖ = Real.sqrt (∫ x, (f x) ^ (2 : ℕ) ∂μ) := by
  rw [norm_eq_sqrt_real_inner f, inner_eq_integral_mul f f]
  simp only [pow_two]

/-- The squared norm of a real-valued L² function is the integral of its pointwise square. -/
theorem norm_sq_eq_integral_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_mul f f]
  simp only [pow_two]

/-- The squared L² norm of the difference of two real-valued L² functions is the integral
of the squared difference of any almost-everywhere representatives `F` and `G`. -/
theorem norm_sub_sq_eq_integral_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}
    {f g : Lp ℝ 2 μ} {F G : Ω → ℝ} (hf : f =ᵐ[μ] F) (hg : g =ᵐ[μ] G) :
    ‖f - g‖ ^ 2 = ∫ ω, (F ω - G ω) ^ 2 ∂μ := by
  calc
    ‖f - g‖ ^ 2 = ∫ ω, ((f - g) ω) ^ 2 ∂μ := norm_sq_eq_integral_sq (f - g)
    _ = ∫ ω, (F ω - G ω) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf, hg, Lp.coeFn_sub f g] with ω hfω hgω hsub
      rw [hsub, Pi.sub_apply, hfω, hgω]

/-- For a positive endpoint `T` and a real inner product space `H`, the canonical inner
product on `L²([0, T]; H)` is the Lebesgue integral over `[0, T]` of the pointwise
inner product. -/
theorem inner_eq_integral_Icc_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} (_hT : 0 < T) (x y : ℝ →₂[volume.restrict (Set.Icc 0 T)] H) :
    ⟪x, y⟫_ℝ = ∫ t in Set.Icc 0 T, ⟪x t, y t⟫_ℝ ∂volume := by
  exact inner_def (𝕜 := ℝ) x y

end MeasureTheory.L2

namespace MeasureTheory

open scoped MeasureTheory InnerProductSpace

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The canonical bracket on square-integrable real functions is the integral of their
pointwise product. -/
instance instInnerMemLpSubmoduleTwo : Inner ℝ (mem_lp_submodule 2 μ) where
  inner f g := ∫ x, (f : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ

/-- The integral-of-product bracket on square-integrable real functions is symmetric,
positive semidefinite and linear in the first variable. -/
instance memLpTwoPreInnerProductSpaceCore :
    PreInnerProductSpace.Core ℝ (mem_lp_submodule 2 μ) where
  toInner := instInnerMemLpSubmoduleTwo (μ := μ)
  conj_inner_symm f g := by
    change (∫ x, (g : Ω → ℝ) x * (f : Ω → ℝ) x ∂μ) =
      ∫ x, (f : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ
    simp only [mul_comm]
  re_inner_nonneg f := by
    change 0 ≤ ∫ x, (f : Ω → ℝ) x * (f : Ω → ℝ) x ∂μ
    exact integral_nonneg fun x ↦ mul_self_nonneg ((f : Ω → ℝ) x)
  add_left f g h := by
    change (∫ x, ((f + g : mem_lp_submodule 2 μ) : Ω → ℝ) x * (h : Ω → ℝ) x ∂μ) =
      (∫ x, (f : Ω → ℝ) x * (h : Ω → ℝ) x ∂μ) +
      (∫ x, (g : Ω → ℝ) x * (h : Ω → ℝ) x ∂μ)
    simp_rw [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add
      ((memLp_of_mem_lp_submodule f).integrable_mul (memLp_of_mem_lp_submodule h))
      ((memLp_of_mem_lp_submodule g).integrable_mul (memLp_of_mem_lp_submodule h))
  smul_left f g r := by
    change (∫ x, ((r • f : mem_lp_submodule 2 μ) : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ) =
      r * (∫ x, (f : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ)
    simp_rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul r (fun x ↦ (f : Ω → ℝ) x * (g : Ω → ℝ) x)

/-- For square-integrable real representatives, the canonical bracket is the integral
of the pointwise product. -/
theorem inner_memLp_two_eq_integral_mul (f g : mem_lp_submodule 2 μ) :
    ⟪f, g⟫_ℝ = ∫ x, (f : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ :=
  rfl

/-- For square-integrable real representatives, the inner product of their `L²(μ)` classes is
the integral of their pointwise product. -/
theorem inner_toLp_eq_integral_mul {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- For a square-integrable real representative, its `L²` seminorm is the square root of the
self-inner product of its canonical class in `L²(μ)`. -/
theorem lpNorm_two_eq_sqrt_inner_toLp {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = Real.sqrt ⟪hf.toLp f, hf.toLp f⟫_ℝ := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable, ← Lp.norm_toLp f hf, norm_eq_sqrt_real_inner]

/-- For a square-integrable real representative, the `L²` seminorm is the square root of the
integral of its pointwise square. -/
theorem lpNorm_two_eq_sqrt_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  simp only [lpNorm_two_eq_sqrt_inner_toLp hf, inner_toLp_eq_integral_mul hf hf, pow_two]

/-- For a square-integrable real function over any measure, the square root of an upper bound
on the integral of its square bounds its extended `L²` seminorm. -/
lemma eLpNorm_two_le_of_integral_sq_le (μ : Measure Ω) {f : Ω → ℝ} (hf_memLp : MemLp f 2 μ)
    {M : ℝ} (hM : ∫ ω, (f ω) ^ 2 ∂μ ≤ M) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  rw [← ofReal_lpNorm hf_memLp, lpNorm_two_eq_sqrt_integral_sq hf_memLp]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hM)

/-- For a square-integrable real representative in `ℒ²(μ)`, the `L²` seminorm is the square root
of its canonical semi-inner product with itself. -/
theorem lpNorm_two_eq_sqrt_inner_memLpSubmodule (f : mem_lp_submodule 2 μ) :
    lpNorm (f : Ω → ℝ) 2 μ = Real.sqrt ⟪f, f⟫_ℝ := by
  simp only [lpNorm_two_eq_sqrt_integral_sq (memLp_of_mem_lp_submodule f),
    inner_memLp_two_eq_integral_mul, pow_two]

end


/-- A square-integrable function into a real inner product space cannot have the
same strictly positive integrated squared coordinate along every vector of an
infinite orthonormal sequence. Finite Bessel bounds constrain the partial sums
of these coordinates by the integral of the squared norm. -/
theorem MemLp.false_of_constant_pos_orthonormal_secondMoment
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Ω} {f : Ω → F} (hf : MemLp f 2 μ)
    {v : ℕ → F} (hv : Orthonormal ℝ v) {c : ℝ} (hc : 0 < c)
    (hmoment : ∀ i, ∫ ω, (inner ℝ (v i) (f ω)) ^ 2 ∂μ = c) : False := by
  let coeff : ℕ → Ω → ℝ := fun i ω ↦ inner ℝ (v i) (f ω)
  have hCoeffInt (i : ℕ) :
      MeasureTheory.Integrable (fun ω ↦ ‖coeff i ω‖ ^ 2) μ := by
    have hCoeffLp : MeasureTheory.MemLp (coeff i) 2 μ := by
      simpa [coeff] using
        (MeasureTheory.MemLp.const_inner (v i) hf)
    simpa using MeasureTheory.MemLp.integrable_norm_pow (p := 2) hCoeffLp (by decide)
  have hfSqInt :
      MeasureTheory.Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
    simpa using MeasureTheory.MemLp.integrable_norm_pow (p := 2) hf (by decide)
  have hCoeffIntegral (i : ℕ) :
      ∫ ω, ‖coeff i ω‖ ^ 2 ∂μ = c := by
    calc
      ∫ ω, ‖coeff i ω‖ ^ 2 ∂μ = ∫ ω, (coeff i ω) ^ 2 ∂μ := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, sq_abs]
      _ = c := hmoment i
  have hpartial (N : ℕ) :
      (N : ℝ) * c ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
    have hsumInt :
        ∫ ω, Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2) ∂μ = (N : ℝ) * c := by
      calc
        ∫ ω, Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2) ∂μ
            =
          Finset.sum (Finset.range N) (fun i ↦ ∫ ω, ‖coeff i ω‖ ^ 2 ∂μ) := by
                simpa using
                  (MeasureTheory.integral_finsetSum
                    (s := Finset.range N)
                    (f := fun i ω ↦ ‖coeff i ω‖ ^ 2)
                    (fun i hi ↦ hCoeffInt i))
        _ = Finset.sum (Finset.range N) (fun _ ↦ c) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact hCoeffIntegral i
        _ = (N : ℝ) * c := by
              simp
    have hsumIntegrable :
        MeasureTheory.Integrable
          (fun ω ↦ Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2)) μ := by
      exact MeasureTheory.integrable_finsetSum (Finset.range N) fun i hi ↦ hCoeffInt i
    have hmono :
        (fun ω ↦ Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2)) ≤ᵐ[μ]
          fun ω ↦ ‖f ω‖ ^ 2 := by
      exact Filter.Eventually.of_forall fun ω ↦ by
        simpa [coeff] using (hv.sum_inner_products_le (s := Finset.range N) (x := f ω))
    calc
      (N : ℝ) * c =
          ∫ ω, Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2) ∂μ := by
            symm
            exact hsumInt
      _ ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
            MeasureTheory.integral_mono_ae hsumIntegrable hfSqInt hmono
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ ω, ‖f ω‖ ^ 2 ∂μ) / c)
  have hstrict : ∫ ω, ‖f ω‖ ^ 2 ∂μ < (N : ℝ) * c := by
    have hmul := (div_lt_iff₀ hc).mp hN
    simpa [mul_comm] using hmul
  have hle := hpartial N
  linarith

end MeasureTheory

end
