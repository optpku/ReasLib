module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
public import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
public import ReasLib.Optimization.Problems.AlternatingMinimization

@[expose] public section

universe u

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, NormedSpace ℝ (Ei i)]

/- The standing composite-model assumptions for Algorithm 14.3: each block term `g_i` is proper,
closed, convex, and continuous on its effective domain; the smooth term `f` never takes the value
`-∞`, is closed with convex effective domain, is differentiable on
`interior (effective_domain f)`, and the effective domain of the block-separable regularizer
`separableSum g` lies in `interior (effective_domain f)`. -/
#check (IsAlternatingMinimizationCompositeModel :
  (((i : Fin p) → Ei i) → EReal) → ((i : Fin p) → Ei i → EReal) → Prop)

#check (IsAlternatingMinimizationCompositeModel.f_effective_domain_nonempty :
  ∀ {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal},
    IsAlternatingMinimizationCompositeModel f g → (effective_domain f).Nonempty)

/- Assumption 14.6 canonically implies that the smooth term `f` is proper. -/
#check (IsAlternatingMinimizationCompositeModel.f_proper :
  ∀ {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal},
    IsAlternatingMinimizationCompositeModel f g → IsProperExtendedRealFunction f)

#check (IsAlternatingMinimizationCompositeModel.instIsProperExtendedRealFunction :
  ∀ {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal},
    IsAlternatingMinimizationCompositeModel f g → IsProperExtendedRealFunction f)

end
