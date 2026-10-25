module

public import ReasLib.Analysis.Normed.Average

/- Definition 8.22: partial_averaging_weight defines the normalized half-history coefficients. -/
#check (partial_averaging_weight :
  {G : Type _} → [Norm G] → (ℕ → ℝ) → (ℕ → G) → ℕ → ℕ → ℝ)

/- Definition 8.22: partial_averaging_weight_eq gives the complete coefficient equation. -/
#check (partial_averaging_weight_eq :
  ∀ {G : Type _} [Norm G] (γ : ℕ → ℝ) (g : ℕ → G) (k n : ℕ),
    partial_averaging_weight γ g k n =
      (γ n / ‖g n‖) / Finset.sum (Finset.Icc (k / 2) k) (fun j ↦ γ j / ‖g j‖))

/- Definition 8.22: partial_averaging_sequence defines the weighted half-history iterates. -/
#check (partial_averaging_sequence :
  {E : Type _} → {G : Type _} → [AddCommMonoid E] → [Module ℝ E] → [Norm G] →
    (ℕ → E) → (ℕ → ℝ) → (ℕ → G) → ℕ → E)

/- Definition 8.22: partial_averaging_sequence_apply gives the complete iterate equation. -/
#check (partial_averaging_sequence_apply :
  ∀ {E : Type _} {G : Type _} [AddCommMonoid E] [Module ℝ E] [Norm G]
    (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ),
    partial_averaging_sequence x γ g k =
      Finset.sum (Finset.Icc (k / 2) k) fun n ↦ partial_averaging_weight γ g k n • x n)
