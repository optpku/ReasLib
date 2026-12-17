/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance
public import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Joint directional derivatives for a nonlinear pullback

The inner map may depend on all coordinates. The formula includes the
mixed Hessian term from the acceleration of the lifted line.
-/

public section

open ReasLib
open scoped Gradient

namespace ConvexAnalysis

variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  {g : E → B} {Φ : B → ℝ} {F : E → ℝ} {x : E}

theorem hessian_diagonal_eq_second (f : E → ℝ) (x h : E) :
    inner ℝ h (hessian f x h) = secondDirectionalFDeriv f x h := by
  rw [real_inner_comm, hessian_apply_inner]
  have hvec : ![h, h] = fun _ : Fin 2 => h := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]

omit [CompleteSpace E] in
private theorem line_diag {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : E → A} {n : ℕ} (hf : ContDiffAt ℝ n f x) (h : E) :
    iteratedDeriv n (fun t : ℝ => f (x + t • h)) 0 =
      iteratedFDeriv ℝ n f x (fun _ => h) := by
  have h₀ : ContDiffAt ℝ n f (x + (0 : ℝ) • h) := by simpa using hf
  simpa using iteratedDeriv_comp_add_smul h₀

/-- The two terms in the Hessian of a pullback. -/
theorem hessian_diagonal_comp (hg : ContDiffAt ℝ 3 g x) (hΦ : ContDiffAt ℝ 3 Φ (g x))
    (h : E) :
    inner ℝ h (hessian (Φ ∘ g) x h) =
      inner ℝ (fderiv ℝ g x h) (hessian Φ (g x) (fderiv ℝ g x h)) +
      inner ℝ (∇ Φ (g x)) (secondDirectionalFDeriv g x h) := by
  let p : ℝ → B := fun t => g (x + t • h)
  have h0 : p 0 = g x := by simp [p]
  have hg0 : ContDiffAt ℝ 3 g (x + (0 : ℝ) • h) := by simpa using hg
  have hp : ContDiffAt ℝ 3 p 0 := hg0.comp 0 (by fun_prop)
  have hd : deriv p 0 = fderiv ℝ g x h := by
    simpa [p] using deriv_comp_add_smul_of_differentiableAt (hg0.differentiableAt (by norm_num))
  have hk : ContDiffAt ℝ 2 Φ (p 0) := h0.symm ▸ hΦ.of_le (by norm_num)
  have hc : ContDiffAt ℝ (2 : ℕ) (Φ ∘ g) x := (hΦ.comp x hg).of_le (by norm_num)
  rw [hessian_diagonal_eq_second, hessian_diagonal_eq_second, inner_gradient_left]
  unfold secondDirectionalFDeriv
  rw [← line_diag hc h]
  change iteratedDeriv 2 (Φ ∘ p) 0 = _
  have hd2 : iteratedDeriv 2 p 0 = secondDirectionalFDeriv g x h :=
    line_diag (n := 2) (hg.of_le (by norm_num)) h
  rw [iteratedDeriv_vcomp_two hk (hp.of_le (by norm_num)), hd, hd2, h0]

omit [CompleteSpace E] in
/-- The cubic chain rule on the whole ambient space. -/
theorem cubic_diagonal_comp (hg : ContDiffAt ℝ 3 g x) (hΦ : ContDiffAt ℝ 3 Φ (g x))
    (h : E) :
    thirdDirectionalFDeriv (Φ ∘ g) x h =
      thirdDirectionalFDeriv Φ (g x) (fderiv ℝ g x h) +
      3 * inner ℝ (hessian Φ (g x) (fderiv ℝ g x h)) (secondDirectionalFDeriv g x h) +
      inner ℝ (∇ Φ (g x)) (thirdDirectionalFDeriv g x h) := by
  let p : ℝ → B := fun t => g (x + t • h)
  have h0 : p 0 = g x := by simp [p]
  have hg0 : ContDiffAt ℝ 3 g (x + (0 : ℝ) • h) := by simpa using hg
  have hp : ContDiffAt ℝ 3 p 0 := hg0.comp 0 (by fun_prop)
  have hd : deriv p 0 = fderiv ℝ g x h := by
    simpa [p] using deriv_comp_add_smul_of_differentiableAt (hg0.differentiableAt (by norm_num))
  have hd2 : iteratedDeriv 2 p 0 = secondDirectionalFDeriv g x h :=
    line_diag (n := 2) (hg.of_le (by norm_num)) h
  have hd3 : iteratedDeriv 3 p 0 = thirdDirectionalFDeriv g x h :=
    line_diag (n := 3) (hg.of_le (by norm_num)) h
  have hk : ContDiffAt ℝ 3 Φ (p 0) := h0.symm ▸ hΦ
  have hc : ContDiffAt ℝ (3 : ℕ) (Φ ∘ g) x := (hΦ.comp x hg).of_le (by norm_num)
  have hs := (hΦ.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
    (v := secondDirectionalFDeriv g x h) (w := fderiv ℝ g x h)
  unfold thirdDirectionalFDeriv
  rw [← line_diag hc h, inner_gradient_left, hessian_apply_inner]
  change iteratedDeriv 3 (Φ ∘ p) 0 = _
  rw [iteratedDeriv_vcomp_three hk hp, hd, hd2, hd3, h0, hs]
  simp only [thirdDirectionalFDeriv, two_smul]
  ring

/-- A constant multiple of a penalty contributes linearly to the first three
directional derivatives. -/
theorem barrier_sum_derivatives {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hF : ContDiffAt ℝ 3 F x) (b : ℝ) (h : E) :
    inner ℝ (∇ (f + b • F) x) h = inner ℝ (∇ f x) h + b * inner ℝ (∇ F x) h ∧
    inner ℝ h (hessian (f + b • F) x h) =
      inner ℝ h (hessian f x h) + b * inner ℝ h (hessian F x h) ∧
    thirdDirectionalFDeriv (f + b • F) x h =
      thirdDirectionalFDeriv f x h + b * thirdDirectionalFDeriv F x h := by
  have hscaled : ContDiffAt ℝ 3 (b • F) x := contDiffAt_const.smul hF
  refine ⟨?_, ?_, ?_⟩
  · simp only [inner_gradient_left]
    rw [fderiv_add (hf.differentiableAt (by norm_num))
      (hscaled.differentiableAt (by norm_num)),
      fderiv_const_smul (hF.differentiableAt (by norm_num))]
    rfl
  · simp only [hessian_diagonal_eq_second, secondDirectionalFDeriv]
    rw [iteratedFDeriv_add_apply (hf.of_le (by norm_num)) (hscaled.of_le (by norm_num)),
      iteratedFDeriv_const_smul_apply (hF.of_le (by norm_num))]
    rfl
  · unfold thirdDirectionalFDeriv
    rw [iteratedFDeriv_add_apply (hf.of_le (by norm_num)) (hscaled.of_le (by norm_num)),
      iteratedFDeriv_const_smul_apply (hF.of_le (by norm_num))]
    rfl

end ConvexAnalysis
