import ReasLib.Optimization.Algorithms.ADMM.Convex
import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethod
import ReasLib.Analysis.Convex.Subdifferential.Lipschitz
namespace ADMMPublicUsage
noncomputable section
open Set InnerProductSpace Filter Topology
section
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ} {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F}
variable {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F}
variable (h : ADMM.IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y)
variable (hf₁ : ConvexOn ℝ univ f₁) (hf₂ : ConvexOn ℝ univ f₂)
variable (hρ : 0 < ρ) (hτ : 0 < τ ∧ τ < (1+√5)/2)
variable (hk : ∃ a₁ a₂ ell, ADMM.IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell))
include h hf₁ hf₂ hρ hτ hk

example : Summable (fun n => ‖A₁ (x₁ n)+A₂ (x₂ n)-b‖^2) :=
  h.summable_residual_sq hf₁ hf₂ hρ hτ hk

example : Summable (fun n => ‖A₂ (x₂ (n+1)-x₂ n)‖^2) :=
  h.summable_second_image_step_sq hf₁ hf₂ hρ hτ hk

example (hA₁ : Function.Injective A₁) (hA₂ : Function.Injective A₂) :
    ∃ a₁ a₂ ell, ADMM.IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell) ∧
      Tendsto (fun n => (x₁ n,x₂ n,y n)) atTop (𝓝 (a₁,a₂,ell)) :=
  h.exists_kkt_tendsto hf₁ hf₂ hρ hτ hk hA₁ hA₂

example (hA₁ : Function.Injective A₁) (hA₂ : Function.Injective A₂) :
    Bornology.IsBounded (range (fun n => (x₁ n,x₂ n,y n))) := by
  obtain ⟨u,v,z,_,ht⟩ := h.exists_kkt_tendsto hf₁ hf₂ hρ hτ hk hA₁ hA₂
  exact Metric.isBounded_range_of_tendsto _ ht

omit hk in
example (a₁ : E₁) (a₂ : E₂) (ell : F)
    (hK : ADMM.IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell)) (n : ℕ+) :
    ADMM.potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ n) (x₂ n) (y n) -
      ADMM.potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ (n+1)) (x₂ (n+1)) (y (n+1)) ≥
      min τ (1+τ-τ^2)*ρ*‖A₂ (x₂ n-x₂ (n+1))‖^2 +
      min 1 (1+1/τ-τ)*ρ*‖A₁ (x₁ (n+1)-a₁)+A₂ (x₂ (n+1)-a₂)‖^2 :=
  h.potential_descent hf₁ hf₂ hρ hτ a₁ a₂ ell hK n
end

-- The specification also makes sense in infinite-dimensional real normed spaces.
example {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (f : X → ℝ) (g : Y → ℝ) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z)
    (b : Z) (ρ τ : ℝ) (x : ℕ → X) (y : ℕ → Y) (z : ℕ → Z)
    (h : ADMM.IsOrbit f g A B b ρ τ x y z) :
    ∀ k, z (k+1)=z k+(τ*ρ) • (A (x (k+1))+B (y (k+1))-b) := h.2.2

end
end ADMMPublicUsage
namespace SGMPublicUsage
noncomputable section
open Set InnerProductSpace
open scoped NNReal BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x g : ℕ → E} {a : ℕ → ℝ} {n : ℕ}

example {G : NNReal} (h : LipschitzWith G f) {z : E} {p : StrongDual ℝ E}
    (hp : p∈subdifferentialAt f z) : ‖p‖≤G := h.norm_le_of_mem_subdifferentialAt hp

example (hn : 0<n) (ha : ∀ i<n,0≤a i) (hg : ∀ i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hu : ∀ i<n,x (i+1)=x i-a i • g i) (G : NNReal) (hG : ∀ i<n,‖g i‖≤G) (z : E) :
    2*(∑ i∈Finset.range n,a i)*(sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z) ≤
      ‖x 0-z‖^2+(G:ℝ)^2*∑ i∈Finset.range n,(a i)^2 :=
  subgradient_running_best_bound n hn ha hg hu G hG z

example {t : ℝ} (hn : 0<n) (ht : 0<t) (hg : ∀ i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hu : ∀ i<n,x (i+1)=x i-t • g i) (G : NNReal) (hG : ∀ i<n,‖g i‖≤G) (z : E) :
    sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z ≤ ‖x 0-z‖^2/(2*n*t)+(G:ℝ)^2*t/2 :=
  subgradient_running_best_fixed_step n hn ht hg hu G hG z

example (hn : 0<n) (ha : ∀ i<n,0≤a i) (hg : ∀ i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hu : ∀ i<n,x (i+1)=x i-a i • g i) (G : NNReal) (hG : ∀ i<n,‖g i‖≤G) (z : E)
    (hmin : ∀ i<n,f z≤f (x i)) (s : ℝ) (hs : 0<s) (had : ∀ i<n,a i*‖g i‖=s) :
    sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z ≤
      (G:ℝ)*‖x 0-z‖^2/(2*n*s)+(G:ℝ)*s/2 :=
  subgradient_running_best_fixed_distance n hn ha hg hu G hG z hmin s hs had

example {t : ℝ} (hn : 0<n) (ht : 0<t) (hg : ∀ i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hu : ∀ i<n,x (i+1)=x i-t • g i) (hG : ∀ i<n,‖g i‖≤0) (z : E) :
    sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z ≤ ‖x 0-z‖^2/(2*n*t) := by
  simpa using subgradient_running_best_fixed_step n hn ht hg hu 0 hG z

example (hn : 0<n) (ha : ∀ i<n,0≤a i) (hg : ∀ i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hu : ∀ i<n,x (i+1)=x i-a i • g i) (hG : ∀ i<n,‖g i‖≤0) (z : E)
    (hmin : ∀ i<n,f z≤f (x i)) (s : ℝ) (hs : 0<s) (had : ∀ i<n,a i*‖g i‖=s) :
    sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z ≤ 0 := by
  simpa using subgradient_running_best_fixed_distance n hn ha hg hu 0 hG z hmin s hs had

end
end SGMPublicUsage
