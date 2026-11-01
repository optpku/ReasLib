module

public import Mathlib.Analysis.Normed.Group.Real
public import ReasLib.Analysis.Optimization.ScalarProximal
public import ReasLib.Analysis.Real.Interval
public import ReasLib.MergeRecovery.PrivateAccess
public import ReasLib.Optimization.Proximal.Basic

@[expose] public section

section

noncomputable section

section NormedGroup
universe u
variable {E : Type u} [NormedAddCommGroup E]

-- Proof sketch: unfold `prox[extendedIndicator C] x` and `extendedIndicator`. On `C`, the
-- proximal objective reduces to `(1 / 2) ‖y - x‖^2`, while outside `C` it is `⊤`, so its
-- minimizers are exactly the minimizers of `y ↦ ‖y - x‖^2` on `C`. Because `t ↦ t^2` is strictly
-- increasing on `[0, ∞)`, these are the same as the minimizers of `y ↦ ‖y - x‖` on `C`, namely
-- the points of `P[C] x`.
/- For a nonempty set `C`, the proximal mapping of the indicator function `δ_C`
coincides with the set-valued projection mapping `P_C`. -/
theorem source0_prox_extendedIndicator_eq_projection_mapping (C : Set E) (hC : C.Nonempty) (x : E) :
    prox[extendedIndicator C] x = P[C] x := by
  ext y
  rw [mem_proximal_mapping_iff, mem_projection_mapping_iff, isMinOn_univ_iff]
  constructor
  · intro hy
    rcases hC with ⟨z, hz⟩
    have hyC : y ∈ C := by
      by_contra hyC
      have hyz : proximal_objective (extendedIndicator C) x y ≤
          proximal_objective (extendedIndicator C) x z := hy z
      have hytop : proximal_objective (extendedIndicator C) x y = ⊤ := by
        calc
          proximal_objective (extendedIndicator C) x y =
              (⊤ : EReal) + (((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
                simp [proximal_objective, extendedIndicator, hyC]
          _ = ⊤ := EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
      have hzcoe : proximal_objective (extendedIndicator C) x z =
          ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
        simp [proximal_objective, extendedIndicator, hz]
      rw [hytop, hzcoe] at hyz
      have hnot : ¬ ((⊤ : EReal) ≤ ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
        simpa [top_le_iff] using
          (EReal.coe_ne_top (((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ))))
      exact (hnot hyz).elim
    refine ⟨hyC, ?_⟩
    rw [isMinOn_iff]
    intro v hv
    have hyv :
        proximal_objective (extendedIndicator C) x y ≤
          proximal_objective (extendedIndicator C) x v :=
      hy v
    have hyv' : ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
        ((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
      simpa [proximal_objective, extendedIndicator, hyC, hv] using hyv
    have hyv'' : (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) := by
      exact_mod_cast hyv'
    have hsq : ‖y - x‖ ^ (2 : ℕ) ≤ ‖v - x‖ ^ (2 : ℕ) := by
      exact le_of_mul_le_mul_left hyv'' (by norm_num)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rintro ⟨hyC, hy⟩
    rw [isMinOn_iff] at hy
    intro v
    by_cases hv : v ∈ C
    · have hyv : ‖y - x‖ ≤ ‖v - x‖ := hy v hv
      have hsq : ‖y - x‖ ^ (2 : ℕ) ≤ ‖v - x‖ ^ (2 : ℕ) := by
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hyv
      have hscale : (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      have hscale' : ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
          ((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
        exact_mod_cast hscale
      simpa [proximal_objective, extendedIndicator, hyC, hv] using hscale'
    · have hvtop : proximal_objective (extendedIndicator C) x v = ⊤ := by
        calc
          proximal_objective (extendedIndicator C) x v =
              (⊤ : EReal) + (((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
                simp [proximal_objective, extendedIndicator, hv]
          _ = ⊤ := EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
      rw [hvtop]
      exact le_top

end NormedGroup

/- The proximal mapping of the indicator of `[0, η]` is the singleton given by the clamp `min (max x 0) η.toReal` for finite η and by `max x 0` for infinite η. -/
