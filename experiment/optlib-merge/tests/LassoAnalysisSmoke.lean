import ReasLib
import experiment.«optlib-merge».tests.LassoAnalysisRecovery
noncomputable section
open Matrix Set OptlibRecovery.LassoAnalysis
open scoped InnerProductSpace

example (A : Matrix (Fin 2) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin 3) => (A *ᵥ u) ⬝ᵥ (A *ᵥ u))
      (WithLp.toLp 2 ((2:ℝ) • (Aᵀ *ᵥ (A *ᵥ x)))) x := quadratic_gradient (n:=3) (m:=2) x
example (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin 3) => (1/2:ℝ)*‖WithLp.toLp 2 (A *ᵥ u-b)‖^2)
      (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x-b))) x := affine_sq_gradient (n:=3) (m:=2) x
example (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ) :
    ConvexOn ℝ univ (fun u : EuclideanSpace ℝ (Fin 3) => (1/2:ℝ)*‖WithLp.toLp 2 (A *ᵥ u-b)‖^2) :=
  affine_sq_convex (n:=3) (m:=2)
example (μ : ℝ) (hμ : 0 ≤ μ) : ConvexOn ℝ univ
    (fun x : EuclideanSpace ℝ (Fin 3) => μ * ∑ i : Fin 3, ‖x i‖) := by
  simpa only [Pi.smul_apply, smul_eq_mul] using (norm_one_convex (n:=3)).smul hμ

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
example (A : E →L[ℝ] F) (b : F) (x : E) :
    HasGradientAt (fun u:E => -‖A u-b‖^2) ((-2:ℝ) • A.adjoint (A x-b)) x := by
  simpa using A.hasGradientAt_const_mul_norm_sub_sq (-1) b x
example (b : F) (c : ℝ) (x : E) : HasGradientAt
    (fun u:E => c * ‖(0 : E →L[ℝ] F) u-b‖^2) (0:E) x := by
  simpa using (0 : E →L[ℝ] F).hasGradientAt_const_mul_norm_sub_sq c b x
-- The ADMM first-block quadratic penalty reuses the same interface with a shifted residual.
example (A₁ : E →L[ℝ] G) (A₂ : F →L[ℝ] G) (b : G) (ρ : ℝ) (x : E) (z : F) :
    HasGradientAt (fun u:E => (ρ/2)*‖A₁ u+A₂ z-b‖^2)
      (ρ • A₁.adjoint (A₁ x+A₂ z-b)) x := by
  have heq (u:E) : A₁ u-(b-A₂ z)=A₁ u+A₂ z-b := by abel
  have hc : (2:ℝ)*(ρ/2)=ρ := by ring
  simpa only [heq, hc] using
    A₁.hasGradientAt_const_mul_norm_sub_sq (ρ/2) (b-A₂ z) x
-- Canonical L1 norm convexity also supports an empty coordinate space.
example : ConvexOn ℝ univ (norm : PiLp 1 (fun _ : Fin 0 => ℝ) → ℝ) := convexOn_univ_norm
