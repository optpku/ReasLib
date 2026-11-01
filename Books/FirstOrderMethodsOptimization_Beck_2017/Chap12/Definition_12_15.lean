import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Data.EReal.Basic
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Optimization.Algorithms.ProximalGradient.DualBlock

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 12.15: Assumption 12.14 for the dual block proximal-gradient model says that
`f : E → (-∞, ∞]` is proper, closed, and `σ`-strongly convex for a positive parameter
`σ : PosReal`; each `gᵢ : E → (-∞, ∞]` is proper, closed, and convex; and the qualification
`ri (dom f) ∩ ⋂ i, ri (dom gᵢ) ≠ ∅` holds. -/
#check (_root_.IsDualBlockProximalGradientProblem :
  ∀ {p : ℕ}, (E → EReal) → (Fin p → E → EReal) → PosReal → Prop)

/- The block relative-interior qualification is equivalent to the source wording that there is a
point lying in `ri (dom f)` and in `ri (dom gᵢ)` for every block `i`. -/
#check (_root_.qualification_nonempty_iff_exists_mem_intrinsicInterior :
  ∀ {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal),
    (intrinsicInterior ℝ (effective_domain f) ∩
      ⋂ i : Fin p, intrinsicInterior ℝ (effective_domain (g i))).Nonempty ↔
      ∃ xHat,
        xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
        ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)))

/- Assumption 12.14 canonically provides properness of the primal term `f`. -/
#check (_root_.IsDualBlockProximalGradientProblem.toIsProperExtendedRealFunction :
  ∀ {p : ℕ} {f : E → EReal} (g : Fin p → E → EReal) (σ : PosReal)
    [h : IsDualBlockProximalGradientProblem f g σ], IsProperExtendedRealFunction f)

/- Assumption 12.14 provides a point lying in `ri (dom f)` and in every block relative interior
`ri (dom gᵢ)`. -/
#check (_root_.IsDualBlockProximalGradientProblem.exists_mem_intrinsicInterior :
  ∀ {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}
    (h : IsDualBlockProximalGradientProblem f g σ),
    ∃ xHat,
      xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
      ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)))

end
