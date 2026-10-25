import ReasLib.Optimization.Algorithms.ProximalGradient.ExtendedReal
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.ERealStationarity
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Finite-valued constrained Fermat feeds both limiting-normal topologies, without
-- convexity, closedness or completeness of the feasible set or space.
theorem constrained_limiting_normal {f : E → ℝ} {C : Set E} {x : E}
    {p : StrongDual ℝ E} (hmin : IsLocalMinOn f C x) (hx : x ∈ C)
    (hf : HasFDerivAt f p x) : -p ∈ weakStarLimitingNormalCone C x :=
  strongLimitingNormalCone_subset_weakStarLimitingNormalCone C x
    (frechetNormalCone_subset_strongLimitingNormalCone C x
      (hmin.neg_mem_frechetNormalCone hx hf))

-- Infinite local minima do not have a Fréchet subgradient under the finite-base convention.
example (x : E) : IsLocalMin (fun _ : E => (⊥ : EReal)) x ∧
    frechetSubdifferential (fun _ : E => (⊥ : EReal)) x = ∅ :=
  ⟨isLocalMin_const,frechetSubdifferential_eq_empty_of_eq_bot rfl⟩

-- Zero scaling really changes this boundary; it cannot enter the positive-scaling iff.
example (x : E) : (0 : StrongDual ℝ E) ∈
      frechetSubdifferential (fun _ : E => (0 : EReal)*⊤) x ∧
    frechetSubdifferential (fun _ : E => (⊤ : EReal)) x = ∅ := by
  refine ⟨?_,frechetSubdifferential_eq_empty_of_eq_top rfl⟩
  have hmin : IsLocalMin (fun _ : E => (0 : EReal)) x := isLocalMin_const
  simpa only [zero_mul] using hmin.zero_mem_frechetSubdifferential ⟨0,rfl⟩

-- Smooth barriers use local normal geometry, including at points outside the set.
example {f : E → ℝ} {C : Set E} {x : E} {p q : StrongDual ℝ E}
    (hf : HasFDerivAt f p x) :
    q ∈ frechetSubdifferential (fun y => extendedIndicator C y+(f y : EReal)) x ↔
      q-p ∈ frechetNormalCone C x := hf.mem_frechetSubdifferential_add_real_iff

example {F : E → EReal} {h : E → ℝ} {x : E} {p : StrongDual ℝ E}
    (hh : HasFDerivAt h p x) (hx : F x = ⊤) :
    frechetSubdifferential (fun y => F y+(h y : EReal)) x = ∅ := by
  ext q
  rw [hh.mem_frechetSubdifferential_add_real_iff,
    frechetSubdifferential_eq_empty_of_eq_top hx]
  simp
end Normed

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The supplied vector derivative gives a weak-star-sequential limiting residual
-- without a CompleteSpace instance or any smoothness assumption at the old point.
theorem provided_derivative_limiting_residual {f : E → ℝ} {g : E → EReal}
    {x y v w : E} {t : ℝ} (ht : 0 < t) (hfinite : ∃ r : ℝ, g y = (r : EReal))
    (hp : y ∈ prox[fun u => (t : EReal)*g u] (x-t • v))
    (hf : HasFDerivAt f (toDualMap ℝ E w) y) :
    toDualMap ℝ E (t⁻¹ • (x-y)+(w-v)) ∈
      weakStarLimitingSubdifferential (fun u => g u+(f u : EReal)) y :=
  strongLimitingSubdifferential_subset_weakStarLimitingSubdifferential _ _
    (frechetSubdifferential_subset_strongLimitingSubdifferential _ _
      (proximal_frechet_residual_of_hasFDerivAt ht hfinite hp hf))
end Inner

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- A deliberately large step (tL=2) exercises stationarity independently of descent.
theorem large_step_residual {f : E → ℝ} {g : E → EReal} {x y : E}
    (hf : is_l_smooth_on f univ 1) (hfinite : ∃ r : ℝ, g y = (r : EReal))
    (hp : y ∈ prox[fun u => (2 : EReal)*g u] (x-(2 : ℝ) • gradient f x)) :
    ‖(2 : ℝ)⁻¹ • (x-y)+(gradient f y-gradient f x)‖ ≤ (3/2 : ℝ)*‖y-x‖ := by
  have h := hf.proximal_gradient_frechet_residual_ereal (by norm_num : (0:ℝ)<2) hfinite hp
  convert h.2 using 1 <;> norm_num

-- Nonconvex projected gradient supplies the finite-value premise, with no
-- convexity/closedness assumption and no feasibility premise on the old point.
theorem projected_limiting_residual {f : E → ℝ} {C : Set E} {x y : E} {t : ℝ}
    {L : NNReal} (hf : is_l_smooth_on f univ L) (ht : 0 < t)
    (hy : y ∈ P[C] (x-t • gradient f x)) :
    toDualMap ℝ E (t⁻¹ • (x-y)+(gradient f y-gradient f x)) ∈
      strongLimitingSubdifferential (fun u => extendedIndicator C u+(f u : EReal)) y := by
  have hyC := (mem_projection_mapping_iff.mp hy).1
  have he : (fun u => (t : EReal)*extendedIndicator C u) = extendedIndicator C := by
    funext u
    by_cases hu : u ∈ C
    · simp [extendedIndicator_of_mem hu]
    · simp [extendedIndicator_of_not_mem hu,EReal.mul_top_of_pos (EReal.coe_pos.mpr ht)]
  have hp : y ∈ prox[fun u => (t : EReal)*extendedIndicator C u] (x-t • gradient f x) := by
    rw [he,prox_extendedIndicator_eq_projection_mapping C ⟨y,hyC⟩]
    exact hy
  exact frechetSubdifferential_subset_strongLimitingSubdifferential _ _
    (hf.proximal_gradient_frechet_residual_ereal ht ⟨0,by simpa using extendedIndicator_of_mem hyC⟩ hp).1
end Hilbert
end OptlibRecovery.ERealStationarity
