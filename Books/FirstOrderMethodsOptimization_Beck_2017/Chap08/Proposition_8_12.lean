module

public import ReasLib.Optimization.Algorithms.Feasibility.PartialAveraging

#check (dual_projected_subgradient_feasible_set :
  {E : Type _} → {m : ℕ} → Set E → (Fin m → E → ℝ) → Set E)

#check (mem_dual_projected_subgradient_feasible_set :
  ∀ {E : Type _} {m : ℕ} {X : Set E} {g : Fin m → E → ℝ} {y : E},
    y ∈ dual_projected_subgradient_feasible_set X g ↔
      y ∈ X ∧ ∀ i : Fin m, g i y ≤ 0)

#check (rate_bound_of_iteration_count_lb :
  ∀ (M ε : ℝ) (k : ℕ), 0 ≤ M → 0 < ε →
    M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) →
      M / Real.sqrt ((k : ℝ) + 1) ≤ ε)

/- Proposition 8.12: a feasible partial average satisfying the objective-gap rate belongs to
 the feasible `(fOpt + ε)`-sublevel set at the stated iteration threshold. -/
#check (partial_averaging_iterate_mem_feasible_sublevel_set_of_iteration_count :
  ∀ {E : Type _} {G : Type _} [AddCommMonoid E] [Module ℝ E] [Norm G] {m : ℕ}
    (x : ℕ → E) (γ : ℕ → ℝ) (h : ℕ → G)
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    (fOpt M ε : ℝ) (k : ℕ)
    (hM : 0 ≤ M) (hε : 0 < ε)
    (h_rate : f (partial_averaging_sequence x γ h k) - fOpt ≤
      M / Real.sqrt ((k : ℝ) + 1))
    (h_feasible : partial_averaging_sequence x γ h k ∈
      dual_projected_subgradient_feasible_set X g)
    (hk : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ)),
    partial_averaging_sequence x γ h k ∈
      dual_projected_subgradient_feasible_set X g ∩
        (fun y ↦ (f y : EReal)) ⁻¹' Set.Iic (fOpt + ε : EReal))
