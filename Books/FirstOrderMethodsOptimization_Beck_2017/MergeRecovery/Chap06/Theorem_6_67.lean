import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_10
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_67
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap04.Theorem_4_10
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap06.Theorem_6_30
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap06.Theorem_6_45
import Mathlib
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open InnerProductSpace (toDualMap)
open scoped Pointwise

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma source0_conjugate_div_eq_inv_pos_smul
    (f : E → EReal) (μ : PosReal) :
    (fun y : E ↦ (f∗) y / (μ : EReal)) = ((((1 / μ : PosReal) : EReal) • (f∗))) := by
  -- Rewrite the pointwise scalar action on functions into the textbook division form.
  funext y
  change (f∗) y * (μ : EReal)⁻¹ = (((1 / μ : PosReal) : EReal) * (f∗) y)
  rw [mul_comm]
  congr 1
  show (μ : EReal)⁻¹ = (((1 / μ : PosReal) : EReal))
  simpa using (EReal.coe_inv (μ : ℝ)).symm

/- Helper for Theorem 6.67: the dual proximal point paired with `u = prox_{μ f}(x)` is exactly
`μ⁻¹ • (x - u)` on the conjugate Moreau problem. -/
lemma source0_dual_moreau_prox_eq_singleton
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (μ : PosReal) (x u : E) (hprox : prox[((μ : EReal) • f)] x = {u}) :
    prox[((((1 / μ : PosReal) : EReal) • (f∗)))] ((μ : ℝ)⁻¹ • x) =
      {((μ : ℝ)⁻¹ • (x - u))} := by
  have hdual_singleton :
      prox[(((μ : EReal) • f)∗)] x = {x - u} :=
    source0_prox_scaled_function_conjugate_eq_singleton_residual
      f hf_proper hf_closed hf_convex μ x u hprox
  have htransport :
      (μ : ℝ) • prox[fun y ↦ (f∗) y / (μ : EReal)] ((μ : ℝ)⁻¹ • x) = {x - u} := by
    -- First transport the dual proximal problem through the canonical scaling equivalence.
    calc
      (μ : ℝ) • prox[fun y ↦ (f∗) y / (μ : EReal)] ((μ : ℝ)⁻¹ • x)
          = prox[(((μ : EReal) • f)∗)] x := by
            symm
            rw [conjugate_function_primal_pos_real_mul f (μ : ℝ) μ.2]
            simpa [smul_eq_mul] using
              proximal_mapping_smul_precompose_inv_smul (g := f∗) (lam := (μ : ℝ))
                (ne_of_gt μ.2) x
      _ = {x - u} := hdual_singleton
  have hdescaled :
      prox[fun y ↦ (f∗) y / (μ : EReal)] ((μ : ℝ)⁻¹ • x) = {((μ : ℝ)⁻¹ • (x - u))} := by
    -- Then cancel the nonzero scalar `μ` on the singleton proximal set.
    ext z
    have hμ : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
    have hsmul :
        (μ : ℝ) • z ∈ (μ : ℝ) • prox[fun y ↦ (f∗) y / (μ : EReal)] ((μ : ℝ)⁻¹ • x) ↔
          z ∈ prox[fun y ↦ (f∗) y / (μ : EReal)] ((μ : ℝ)⁻¹ • x) := by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (a := (μ : ℝ))
        (A := prox[fun y ↦ (f∗) y / (μ : EReal)] ((μ : ℝ)⁻¹ • x)) (x := (μ : ℝ) • z)
        (ha := hμ)]
      simpa [smul_smul, inv_mul_cancel₀ hμ]
    calc
      z ∈ prox[fun y ↦ (f∗) y / (μ : EReal)] ((μ : ℝ)⁻¹ • x) ↔
          (μ : ℝ) • z ∈ (μ : ℝ) • prox[fun y ↦ (f∗) y / (μ : EReal)] ((μ : ℝ)⁻¹ • x) := by
            simpa using hsmul.symm
      _ ↔ (μ : ℝ) • z ∈ {x - u} := by rw [htransport]
      _ ↔ z ∈ {((μ : ℝ)⁻¹ • (x - u))} := by
            simp only [Set.mem_singleton_iff]
            constructor
            · intro hz
              rw [← hz]
              simpa [smul_smul, inv_mul_cancel₀ hμ]
            · intro hz
              rw [hz]
              simpa [smul_smul, mul_inv_cancel₀ hμ]
  -- Finally rewrite the divided conjugate objective into the textbook `(1 / μ) • f∗` form.
  simpa [source0_conjugate_div_eq_inv_pos_smul] using hdescaled

/- Helper for Theorem 6.67: the scaled proximal singleton gives the Fenchel--Young equality for
the primal point `u` and the dual residual `μ⁻¹ • (x - u)`. -/
end
