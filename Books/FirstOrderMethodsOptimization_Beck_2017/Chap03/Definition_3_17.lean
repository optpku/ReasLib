module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
public import ReasLib.Analysis.Optimization.StationaryPoint
public import ReasLib.Optimization.Optimality.StationaryPoint

@[expose] public section

universe u

open InnerProductSpace (toDual)
open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Definition 3.17: composite stationarity means differentiability of `f` at `x` and membership
of its negative gradient functional in the algebraic subdifferential of `g` at `x`. -/
#check (_root_.is_stationary_point : (E → EReal) → (E → EReal) → E → Prop)

#check (_root_.is_stationary_point_iff :
  ∀ {f g : E → EReal} {x : E},
    is_stationary_point f g x ↔
      is_differentiable_at f x ∧
        (-toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) : Module.Dual ℝ E) ∈ subdifferential g x)

end
