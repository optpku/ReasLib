/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.FilterConvergence

/-!
# Vogel, Theorem 2.19

Bounded linearity and convergence of the filter reconstruction family from (2.24),
in the sense of Definition 2.18.
-/

noncomputable section

open Filter
open scoped Topology BigOperators ENNReal

namespace ContinuousLinearMap.SingularSystem

universe u v w

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/- Theorem 2.19 (1). If each scalar filter `w α` satisfies the uniform inverse bound
`∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C`, then the reconstruction family from `(2.24)` is a
linear regularization scheme in the sense of Definition 2.18. -/
#check (_root_.ContinuousLinearMap.SingularSystem.reconstructionFamily_isLinear :
    ∀ (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C),
    FilterRegularization.IsLinear ℝ (fun α g ↦ S.reconstructionFamily w h_bound α g))

/- vogel | Chap02.Theorem_2_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_19

thm_2_19. Theorem 2.19 (2).

Assume `sup_s |w α (s ^ 2) / s| < ∞` for each `α`, that
`w α (s ^ 2) → 1` for each `s > 0` along the limiting parameter filter `lα`,
that `αChoice δ` tends to `lα` as `δ → 0+`, and that
`‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ → 0` as `δ → 0+`. Then the reconstruction
family from `(2.24)` converges to `K†` on `K.range`, realized here by the canonical
range inverse `fun g ↦ (K.kerOrthogonalEquivRange.symm g : H₁)` on exact data in `K.range`.

The scalar filter additionally carries the explicit uniform bound `|w α (s ^ 2)| ≤ M`.
The TSVD filter (1.11) and Tikhonov filter (1.13) with its usual positive regularization
parameter have multipliers bounded by one. The Landweber
filter (1.38) has this bound on the spectrum when the step size makes the residual factor
`1 - τ s ^ 2` lie in `[0, 1]`. The uniform bound is used in the infinite-length branch
to control transport from the exact datum to a finite truncation.
-/
#check (_root_.ContinuousLinearMap.SingularSystem.reconstructionFamily_convergesTo_rangeInverse :
    ∀ (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)),
    FilterRegularization.ConvergesTo K
      (fun α g ↦ S.reconstructionFamily w h_bound α g)
      (fun g ↦ (K.kerOrthogonalEquivRange.symm g : H₁)))

public section

/-- Theorem 2.19 (1). If each scalar filter `w α` satisfies the uniform inverse bound
`∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C`, then the reconstruction family from `(2.24)` is a
linear regularization scheme in the sense of Definition 2.18. -/
theorem reconstructionOperator_isLinear
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C) :
    FilterRegularization.IsLinear ℝ (fun α g ↦ S.reconstructionFamily w h_bound α g) := by
  exact S.reconstructionFamily_isLinear w h_bound

/-- The reconstruction family from (2.24) converges on exact range data under the
uniform multiplier bound, pointwise filter convergence, and the stated parameter choice. -/
theorem reconstructionOperator_convergesToCanonicalInverseOnRange
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    FilterRegularization.ConvergesTo K
      (fun α g ↦ S.reconstructionFamily w h_bound α g)
      (fun g ↦ (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  exact S.reconstructionFamily_convergesTo_rangeInverse w h_bound M hM0 hM lα αChoice
    h_choice h_pointwise h_norm

end

end ContinuousLinearMap.SingularSystem
