module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open Set Filter

/-- A real function satisfies the normalized logarithm laws on positive arguments:
its derivative is the reciprocal, it is strictly increasing and surjective there,
has the logarithmic endpoint limits, and respects products and rational powers. -/
def LogAxioms (L : ℝ → ℝ) : Prop :=
  L 1 = 0 ∧
    (∀ x > 0, HasDerivAt L (1 / x) x) ∧
    StrictMonoOn L (Set.Ioi 0) ∧
    Function.Surjective (fun x : Set.Ioi (0 : ℝ) => L x) ∧
    Tendsto L (nhdsWithin 0 (Set.Ioi 0)) atBot ∧
    Tendsto L atTop atTop ∧
    (∀ {x y}, 0 < x → 0 < y → L (x * y) = L x + L y) ∧
    (∀ {q : ℚ} {x}, 0 < x → L (Real.rpow x q) = (q : ℝ) * L x)

/-- The real logarithm satisfies the normalized logarithm laws on positive arguments. -/
lemma log_satisfies_LogAxioms : LogAxioms Real.log := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    simpa [one_div] using (Real.hasDerivAt_log hx')
  · simpa using Real.strictMonoOn_log
  · intro y
    refine ⟨⟨Real.exp y, Real.exp_pos y⟩, ?_⟩
    simp
  · simpa using Real.tendsto_log_nhdsGT_zero
  · simpa using Real.tendsto_log_atTop
  · intro x y hx hy
    simpa using (Real.log_mul (ne_of_gt hx) (ne_of_gt hy))
  · intro q x hx
    simpa using (Real.log_rpow (x := x) (y := (q : ℝ)) hx)

/-- A function satisfying the logarithm laws agrees with the real logarithm at every positive argument. -/
lemma logAxioms_eq_log_on_pos {L : ℝ → ℝ} (hL : LogAxioms L) {x : ℝ} (hx : 0 < x) :
    L x = Real.log x := by
  rcases hL with ⟨hL1, hderiv, -, -, -, -, -, -⟩
  have hypos_of_mem : ∀ y ∈ Set.uIcc (1 : ℝ) x, 0 < y := by
    intro y hy
    rcases le_total 1 x with hle | hge
    · have hy' : y ∈ Set.Icc (1 : ℝ) x := by
        simpa [Set.uIcc_of_le hle] using hy
      exact lt_of_lt_of_le zero_lt_one hy'.1
    · have hy' : y ∈ Set.Icc x 1 := by
        simpa [Set.uIcc_of_ge hge] using hy
      exact lt_of_lt_of_le hx hy'.1
  have hderiv' : ∀ y ∈ Set.uIcc (1 : ℝ) x, HasDerivAt L (1 / y) y := by
    intro y hy
    exact hderiv y (hypos_of_mem y hy)
  have hne : ∀ y : ℝ, y ∈ Set.uIcc (1 : ℝ) x → y ≠ 0 := by
    intro y hy
    exact ne_of_gt (hypos_of_mem y hy)
  have hint :
      IntervalIntegrable (fun y : ℝ => 1 / y) MeasureTheory.volume (1 : ℝ) x := by
    simpa using
      (intervalIntegral.intervalIntegrable_one_div (μ := MeasureTheory.volume) (a := (1 : ℝ))
        (b := x) (f := fun y => y) hne continuousOn_id)
  have hInt : ∫ y in (1 : ℝ)..x, (1 / y) = L x - L 1 := by
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := x) (f := L)
        (f' := fun y => 1 / y) hderiv' hint)
  have hInt' : L x - L 1 = ∫ y in (1 : ℝ)..x, (1 / y) := by
    simpa using hInt.symm
  have hInt'' : L x = (∫ y in (1 : ℝ)..x, (1 / y)) + L 1 := by
    calc
      L x = L x - L 1 + L 1 := (sub_add_cancel (L x) (L 1)).symm
      _ = (∫ y in (1 : ℝ)..x, (1 / y)) + L 1 := by simp [hInt']
  have hlog : ∫ y in (1 : ℝ)..x, (1 / y) = Real.log x := by
    simpa using (integral_one_div_of_pos (a := (1 : ℝ)) (b := x) (ha := zero_lt_one) (hb := hx))
  calc
    L x = (∫ y in (1 : ℝ)..x, (1 / y)) + L 1 := hInt''
    _ = ∫ y in (1 : ℝ)..x, (1 / y) := by simp [hL1]
    _ = Real.log x := hlog

/-- Two functions satisfying the logarithm laws agree at every positive argument. -/
lemma logAxioms_unique_on_pos {L₁ L₂ : ℝ → ℝ} (hL₁ : LogAxioms L₁) (hL₂ : LogAxioms L₂)
    {x : ℝ} (hx : 0 < x) : L₁ x = L₂ x := by
  calc
    L₁ x = Real.log x := logAxioms_eq_log_on_pos hL₁ hx
    _ = L₂ x := (logAxioms_eq_log_on_pos hL₂ hx).symm

/-- There exists a real function satisfying the logarithm laws, unique on positive arguments. -/
theorem exists_unique_log_function :
    ∃ L : ℝ → ℝ, LogAxioms L ∧ ∀ L', LogAxioms L' → ∀ {x}, 0 < x → L' x = L x := by
  refine ⟨Real.log, log_satisfies_LogAxioms, ?_⟩
  intro L' hL' x hx
  exact logAxioms_eq_log_on_pos hL' hx

namespace Real

/-- For `a > 0`, the scalar objective `v ↦ log v + a / v` on positive `v` is minimized at `v = a`. -/
lemma log_add_one_le_log_add_div (a v : ℝ) (ha : 0 < a) (hv : 0 < v) :
    Real.log a + 1 ≤ Real.log v + a / v := by
  have hratio : 0 < a / v := by
    positivity
  -- Apply the standard tangent-line upper bound for `log` to the ratio `a / v`.
  have hlog : Real.log (a / v) ≤ a / v - 1 := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div ha.ne' hv.ne'] at hlog
  linarith

/-- If `F` is twice continuously differentiable at `α` and `F α > 0`, the second derivative
of `Real.log ∘ F` at `α` is `F'' / F - (F')² / F²`, evaluated at `α`. -/
lemma iteratedDeriv_two_log_comp_of_pos {F : ℝ → ℝ} {α : ℝ}
    (hF : ContDiffAt ℝ 2 F α) (hF_pos : 0 < F α) :
    iteratedDeriv 2 (fun β ↦ Real.log (F β)) α =
      iteratedDeriv 2 F α / F α - (deriv F α) ^ 2 / (F α) ^ 2 := by
  have hlog : ContDiffAt ℝ 2 Real.log (F α) := (Real.contDiffAt_log).2 hF_pos.ne'
  -- Apply the second-derivative chain rule to `Real.log ∘ F`.
  change iteratedDeriv 2 (Real.log ∘ F) α =
    iteratedDeriv 2 F α / F α - (deriv F α) ^ 2 / (F α) ^ 2
  calc
    iteratedDeriv 2 (Real.log ∘ F) α
        = iteratedDeriv 2 Real.log (F α) * deriv F α ^ 2 +
            deriv Real.log (F α) * iteratedDeriv 2 F α := by
            simpa using iteratedDeriv_comp_two (g := Real.log) (f := F) hlog hF
    _ = (-(F α ^ 2)⁻¹) * deriv F α ^ 2 + (F α)⁻¹ * iteratedDeriv 2 F α := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', deriv_inv]
    _ = iteratedDeriv 2 F α / F α - (deriv F α) ^ 2 / (F α) ^ 2 := by
          field_simp [hF_pos.ne']
          ring

end Real

universe u

/-- The logarithmic transform of a real-valued function `ψ` is its pointwise composition
with the total real logarithm, sending `x` to `Real.log (ψ x)`. -/
noncomputable def logarithmicTransform {X : Type u} (ψ : X → ℝ) : X → ℝ :=
  Real.log ∘ ψ

/-- The logarithmic transform is exactly composition of `ψ` with the real logarithm. -/
theorem logarithmicTransform_def {X : Type u} (ψ : X → ℝ) :
    logarithmicTransform ψ = Real.log ∘ ψ :=
  rfl

/-- The logarithmic transform is computed pointwise by taking the real logarithm of `ψ`. -/
@[simp] theorem logarithmicTransform_apply {X : Type u} (ψ : X → ℝ) (x : X) :
    logarithmicTransform ψ x = Real.log (ψ x) :=
  rfl
