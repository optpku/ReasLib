import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import ReasLib.Analysis.Calculus.DirectionalDerivative

universe u v

open Filter
open scoped Topology

section

variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Finite ι] [Nonempty ι]

/- Theorem 3.9: branch_tendsto_right_of_has_directional_derivative_at -/
#check (_root_.branch_tendsto_right_of_has_directional_derivative_at :
  ∀ {g : E → EReal} {x d : E}
    (hx : x ∈ interior (finite_domain g))
    (hdir : ∃ ℓ : ℝ, has_directional_derivative_at g x d (ℓ : EReal)),
    Tendsto (fun t : ℝ ↦ g (x + t • d)) (𝓝[>] (0 : ℝ)) (𝓝 (g x)))

/- Theorem 3.9: eventually_iSup_eq_iSup_active_branches -/
#check (_root_.eventually_iSup_eq_iSup_active_branches :
  ∀ (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)),
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (⨆ i : ι, f i (x + t • d)) =
        iSup (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦ f i.1 (x + t • d)))

/- Theorem 3.9: directional_derivative_iSup_eq_iSup_active_indices -/
#check (_root_.directional_derivative_iSup_eq_iSup_active_indices :
  ∀ (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)),
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d))

/- Theorem 3.9 -/
#check (_root_.directional_derivative_iSup_eq_iSup_active_indices_of_proper :
  ∀ (f : ι → E → EReal) (x d : E)
    (hproper : ∀ i : ι, IsProperExtendedRealFunction (f i))
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)),
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d))

end
