import ReasLib
import experiment.«optlib-merge».tests.ADMMSchemeRecovery
noncomputable section
open Set InnerProductSpace
open OptlibRecovery.ADMMScheme

example {X F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (J : X → ℝ) (r : X → F) (ℓ : F →L[ℝ] ℝ) (ρ : ℝ) (x : X) :
    augmentedLagrangian J r ℓ ρ x=J x+ℓ (r x)+ρ/2*‖r x‖^2 := rfl
example {X F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (J : X → ℝ) (r : X → F) (ℓ : F →L[ℝ] ℝ) (ρ : ℝ) (x : X) (hx : r x=0) :
    augmentedLagrangian J r ℓ ρ x=J x := by simp [augmentedLagrangian,hx]
example {X F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (J : X → ℝ) (r : X → F) (ℓ : F →L[ℝ] ℝ) (x : X) :
    augmentedLagrangian J r ℓ (-1) x=J x+ℓ (r x)+(-1)/2*‖r x‖^2 := rfl
example {X F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (J : X → ℝ) (r : X → F) (ℓ μ : F →L[ℝ] ℝ) (ρ : ℝ) (x : X) :
    augmentedLagrangian J r (ℓ+μ) ρ x=augmentedLagrangian J r ℓ ρ x+μ (r x) := by
  simp only [augmentedLagrangian,ContinuousLinearMap.add_apply]
  ring

example : Admm_sub_Isunique (fun _ : ℝ => 0) 0 (by intro; simp) ∧
    ¬(∀ y : ℝ, IsMinOn (fun _ : ℝ => 0) univ y → 0=y) := by
  constructor
  · exact ⟨0,fun _=>rfl⟩
  · intro h
    have he := h 1 (by intro; simp)
    norm_num at he

example : (constrained_problem_solutions (fun p : ℝ × ℝ => p.1^2+p.2^2)
      {p | p.1+p.2=1}).Nonempty ∧
    ¬({p : ℝ × ℝ | p.1+p.2=1} ∩
      unconstrained_problem_solutions (fun p : ℝ × ℝ => p.1^2+p.2^2)).Nonempty := by
  constructor
  · refine ⟨(1/2,1/2), ?_⟩
    change (1/2 : ℝ)+1/2=1 ∧ _
    constructor
    · norm_num
    · intro p hp
      change (1/2 : ℝ)^2+(1/2 : ℝ)^2 ≤ p.1^2+p.2^2
      change p.1+p.2=1 at hp
      nlinarith [sq_nonneg (p.1-p.2)]
  · rintro ⟨p,hp,hmin⟩
    change p.1+p.2=1 at hp
    have hz := hmin (show (0,0) ∈ univ from mem_univ _)
    change p.1^2+p.2^2 ≤ (0 : ℝ)^2+0^2 at hz
    nlinarith [sq_nonneg p.1,sq_nonneg p.2,sq_nonneg (p.1-p.2)]

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
example (p : OptProblem E₁ E₂ F) (ρ : ℝ) (x₁ : E₁) (x₂ : E₂) (y : F) :
    Augmented_Lagrangian_Function E₁ E₂ F p ρ (x₁,x₂,y)=
      p.f₁ x₁+p.f₂ x₂+inner ℝ y (p.A₁ x₁+p.A₂ x₂-p.b)+ρ/2*‖p.A₁ x₁+p.A₂ x₂-p.b‖^2 :=
  sourceLagrangian_eq E₁ E₂ F p ρ x₁ x₂ y
example (p : OptProblem E₁ E₂ F) :
    (problemDataEquiv E₁ E₂ F).symm (problemDataEquiv E₁ E₂ F p)=p :=
  (problemDataEquiv E₁ E₂ F).symm_apply_apply p
example (p : ProblemData E₁ E₂ F) :
    problemDataEquiv E₁ E₂ F ((problemDataEquiv E₁ E₂ F).symm p)=p :=
  (problemDataEquiv E₁ E₂ F).apply_symm_apply p
example (p : ADMM E₁ E₂ F) : (orbitDataEquiv E₁ E₂ F).symm (orbitDataEquiv E₁ E₂ F p)=p :=
  (orbitDataEquiv E₁ E₂ F).symm_apply_apply p
example (p : OrbitData E₁ E₂ F) : orbitDataEquiv E₁ E₂ F ((orbitDataEquiv E₁ E₂ F).symm p)=p :=
  (orbitDataEquiv E₁ E₂ F).apply_symm_apply p
example (p : OptProblem E₁ E₂ F) :
    (problemDataEquiv E₁ E₂ F p).f₁=p.f₁ ∧ (problemDataEquiv E₁ E₂ F p).f₂=p.f₂ ∧
    (problemDataEquiv E₁ E₂ F p).A₁=p.A₁ ∧ (problemDataEquiv E₁ E₂ F p).A₂=p.A₂ ∧
    (problemDataEquiv E₁ E₂ F p).b=p.b := ⟨rfl,rfl,rfl,rfl,rfl⟩
example (p : ADMM E₁ E₂ F) :
    (orbitDataEquiv E₁ E₂ F p).x₁=p.x₁ ∧ (orbitDataEquiv E₁ E₂ F p).x₂=p.x₂ ∧
    (orbitDataEquiv E₁ E₂ F p).y=p.y ∧ (orbitDataEquiv E₁ E₂ F p).ρ=p.ρ ∧
    (orbitDataEquiv E₁ E₂ F p).τ=p.τ := ⟨rfl,rfl,rfl,rfl,rfl⟩
example (p : OptProblem E₁ E₂ F) (x₁ : E₁) (x₂ : E₂) (y : F) :
    Convex_KKT x₁ x₂ y p ↔ dualKKTConditions E₁ E₂ F p.f₁ p.f₂ p.A₁ p.A₂ p.b x₁ x₂ (toDualMap ℝ F y) :=
  convexKKT_iff E₁ E₂ F p x₁ x₂ y
example (p : OrbitData E₁ E₂ F) (k : ℕ) :
    IsMinOn (fun u => lagrangianView E₁ E₂ F p.problem p.ρ (p.x₁ (k+1),u,p.y k)) univ (p.x₂ (k+1)) := p.itex₂ k
example (p : OrbitData E₁ E₂ F) (k : ℕ) :
    p.y (k+1)=p.y k+(p.τ*p.ρ) • (p.problem.A₁ (p.x₁ (k+1))+p.problem.A₂ (p.x₂ (k+1))-p.problem.b) := p.itey k
