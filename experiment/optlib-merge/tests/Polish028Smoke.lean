import ReasLib.Optimization.Algorithms.ProximalGradient.ExtendedReal
import ReasLib.Optimization.Algorithms.BCD.Convergence
import ReasLib.Optimization.Algorithms.ADMM.Convex
noncomputable section
open Set Filter Topology InnerProductSpace
section Local
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
example {C : Set E} {x a : E} (hp : x ∈ P[C] a) :
    toDualMap ℝ E (a-x) ∈ strongLimitingNormalCone C x :=
  frechetNormalCone_subset_strongLimitingNormalCone C x
    (sub_mem_frechetNormalCone_of_mem_projection hp)
example {f : E → EReal} {x a : E} (hx : ∃ r : ℝ, f x = (r : EReal))
    (hp : x ∈ prox[f] a) : toDualMap ℝ E (a-x) ∈ weakStarLimitingSubdifferential f x :=
  strongLimitingSubdifferential_subset_weakStarLimitingSubdifferential f x
    (frechetSubdifferential_subset_strongLimitingSubdifferential f x
      (sub_mem_frechetSubdifferential_of_mem_prox hx hp))
example (x : E) : strongLimitingSubdifferential (fun _ : E => (⊥ : EReal)) x = ∅ :=
  strongLimitingSubdifferential_eq_empty_of_eq_bot rfl
example {C : Set E} {x : E} (hx : x ∉ C) : weakStarLimitingNormalCone C x = ∅ :=
  weakStarLimitingNormalCone_eq_empty_of_not_mem hx
example [FiniteDimensional ℝ E] (C : Set E) (x : E) :
    strongLimitingNormalCone C x = weakStarLimitingNormalCone C x :=
  strongLimitingNormalCone_eq_weakStarLimitingNormalCone_of_finiteDimensional C x
example (f : E → ℝ) (x : E) :
    weakStarLimitingSubdifferential (fun y => (f y : EReal)) x =
      weakStarLimitingSubdifferentialAt f x := weakStarLimitingSubdifferential_coe f x
end Local
section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
example {f : E → ℝ} {L : NNReal} (hf : is_l_smooth_on f univ L)
    {C : Set E} {x y : E} {t : ℝ} (ht : 0 < t) (hx : x ∈ C)
    (hy : y ∈ P[C] (x-t • gradient f x)) :
    f y ≤ f x-(1/t-(L:ℝ))/2*‖y-x‖^2 := hf.projected_gradient_descent ht hx hy
end Hilbert
section BCD
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ}
variable {L : NNReal} {t : ℝ} {z : ℕ → WithLp 2 (E × F)}
example
    (horbit : BCD.IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hf : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt f p.fst)
    (hg : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt g p.snd)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) (hstep : t * L < 1)
    (hcompact : IsCompact (closure (range z)))
    (hKL : ∀ p, MapClusterPt p atTop z →
      HasKLAt (BCD.objective f g H)
        (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (BCD.objective f g H) q)) p)
    (hlower : BddBelow (range (fun n => BCD.objective f g H (z n)))) :
    ∃ p, Tendsto z atTop (𝓝 p) ∧
      0 ∈ innerProductLimitingSubdifferentialAt (BCD.objective f g H) p :=
  horbit.tendsto_critical hf hg hH hLip ht hstep hcompact hKL hlower
example {c d : ℕ → ℝ} {T : ℝ} (ho : BCD.IsOrbit f g H c d z)
    (hH : Differentiable ℝ H) (hL : LipschitzWith L (gradient H))
    (hc : ∀ n, 0 < c n) (hd : ∀ n, 0 < d n)
    (hcT : ∀ n, c n ≤ T) (hdT : ∀ n, d n ≤ T) (hT : T*L < 1)
    (hl : BddBelow (range (fun n => BCD.objective f g H (z n)))) :
    Summable (fun n => ‖z (n+1)-z n‖^2) :=
  ho.summable_step_squares_of_block_steps hH hL hc hd hcT hdT hT hl
end BCD
universe u_1 u_2 u_3
example :
∀ {E₁ : Type u_1} {E₂ : Type u_2} {F : Type u_3} [inst : NormedAddCommGroup E₁] [inst_1 : InnerProductSpace ℝ E₁]
  [CompleteSpace E₁] [inst_3 : NormedAddCommGroup E₂] [inst_4 : InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [inst_6 : NormedAddCommGroup F] [inst_7 : InnerProductSpace ℝ F] [CompleteSpace F] {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ}
  {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F} {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F},
  ADMM.IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y →
    ConvexOn ℝ Set.univ f₁ →
      ConvexOn ℝ Set.univ f₂ →
        0 < ρ →
          0 < τ ∧ τ < (1 + √5) / 2 →
            ∀ (a₁ : E₁) (a₂ : E₂) (ell : F),
              ADMM.IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ ((InnerProductSpace.toDualMap ℝ F) ell) →
                ∀ (n : ℕ+),
                  ADMM.potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ ↑n) (x₂ ↑n) (y ↑n) -
                      ADMM.potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ (↑n + 1)) (x₂ (↑n + 1)) (y (↑n + 1)) ≥
                    min τ (1 + τ - τ ^ 2) * ρ * ‖A₂ (x₂ ↑n - x₂ (↑n + 1))‖ ^ 2 +
                      min 1 (1 + 1 / τ - τ) * ρ * ‖A₁ (x₁ (↑n + 1) - a₁) + A₂ (x₂ (↑n + 1) - a₂)‖ ^ 2 := by
  intros E₁ E₂ F _ _ _ _ _ _ _ _ _ f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y h hf₁ hf₂ hρ hτ
  exact h.potential_descent hf₁ hf₂ hρ hτ
example :
∀ {E₁ : Type u_1} {E₂ : Type u_2} {F : Type u_3} [inst : NormedAddCommGroup E₁] [inst_1 : InnerProductSpace ℝ E₁]
  [CompleteSpace E₁] [inst_3 : NormedAddCommGroup E₂] [inst_4 : InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [inst_6 : NormedAddCommGroup F] [inst_7 : InnerProductSpace ℝ F] [CompleteSpace F] {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ}
  {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F} {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F},
  ADMM.IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y →
    ConvexOn ℝ Set.univ f₁ →
      ConvexOn ℝ Set.univ f₂ →
        0 < ρ →
          0 < τ ∧ τ < (1 + √5) / 2 →
            (∃ a₁ a₂ ell, ADMM.IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ ((InnerProductSpace.toDualMap ℝ F) ell)) →
              Summable fun n => ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 := by
  intros E₁ E₂ F _ _ _ _ _ _ _ _ _ f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y h hf₁ hf₂ hρ hτ
  exact h.summable_residual_sq hf₁ hf₂ hρ hτ
example :
∀ {E₁ : Type u_1} {E₂ : Type u_2} {F : Type u_3} [inst : NormedAddCommGroup E₁] [inst_1 : InnerProductSpace ℝ E₁]
  [CompleteSpace E₁] [inst_3 : NormedAddCommGroup E₂] [inst_4 : InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [inst_6 : NormedAddCommGroup F] [inst_7 : InnerProductSpace ℝ F] [CompleteSpace F] {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ}
  {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F} {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F},
  ADMM.IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y →
    ConvexOn ℝ Set.univ f₁ →
      ConvexOn ℝ Set.univ f₂ →
        0 < ρ →
          0 < τ ∧ τ < (1 + √5) / 2 →
            (∃ a₁ a₂ ell, ADMM.IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ ((InnerProductSpace.toDualMap ℝ F) ell)) →
              Summable fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖ ^ 2 := by
  intros E₁ E₂ F _ _ _ _ _ _ _ _ _ f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y h hf₁ hf₂ hρ hτ
  exact h.summable_second_image_step_sq hf₁ hf₂ hρ hτ
