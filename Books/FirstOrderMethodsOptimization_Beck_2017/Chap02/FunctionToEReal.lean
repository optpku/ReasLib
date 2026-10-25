import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Semicontinuity.Basic
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7

import ReasLib.Topology.Instances.EReal.Function
import ReasLib.Analysis.Convex.Function

universe u

namespace Function

section

variable {E : Type u}

/- The canonical extended-real-valued lift of a real-valued potential. -/
#check (Function.toEReal : (E → ℝ) → E → EReal)

/- Evaluating the canonical extended-real-valued lift of a real-valued potential. -/
#check (Function.toEReal_apply : ∀ (ω : E → ℝ) (x : E), ω.toEReal x = (ω x : EReal))

end

section

variable {E : Type u} [Nonempty E]

/- A real-valued function, viewed in `EReal`, is proper. -/
#check (Function.toEReal_isProper : ∀ (ω : E → ℝ), IsProperExtendedRealFunction ω.toEReal)

end

section

variable {E : Type u} [TopologicalSpace E]

/- Continuity of a real-valued function implies lower semicontinuity of its canonical
`EReal` coercion. -/
#check (Function.toEReal_lowerSemicontinuous_of_continuous :
    ∀ {ω : E → ℝ} (hω : Continuous ω), LowerSemicontinuous ω.toEReal)

end

section

variable {E : Type u} [PseudoMetricSpace E]

/- A Lipschitz real-valued function remains lower semicontinuous after coercion to `EReal`. -/
#check (Function.toEReal_lowerSemicontinuous_of_lipschitz :
    ∀ {ω : E → ℝ} {L : NNReal} (hω : LipschitzWith L ω), LowerSemicontinuous ω.toEReal)

end

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/- A convex real-valued function remains convex after coercion to `EReal`. -/
#check (Function.toEReal_isConvexFunction :
    ∀ {ω : E → ℝ} (hω : ConvexOn ℝ Set.univ ω), is_convex_function ω.toEReal)

end

end Function
