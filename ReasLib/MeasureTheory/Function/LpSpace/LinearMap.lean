/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Realizing linear families of functions as operators into Lᵖ -/

public section

open MeasureTheory
open scoped ENNReal

namespace LinearMap

variable {𝕜 V X E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure X} {p : ℝ≥0∞}
  (f : V →ₗ[𝕜] X → E) (h : ∀ v, MemLp (f v) p μ)

/-- Pass a pointwise linear family to equivalence classes modulo almost-everywhere equality. -/
@[expose] noncomputable def toLpLinear : V →ₗ[𝕜] Lp E p μ where
  toFun v := (h v).toLp _
  map_add' v w := (MemLp.toLp_congr (h _) ((h v).add (h w))
    (.of_eq (f.map_add v w))).trans (MemLp.toLp_add _ _)
  map_smul' c v := (MemLp.toLp_congr (h _) ((h v).const_smul c)
    (.of_eq (f.map_smul c v))).trans (MemLp.toLp_const_smul _ _)

variable [Fact (1 ≤ p)] {C : ℝ} (hC : 0 ≤ C)
  (hb : ∀ v, eLpNorm (f v) p μ ≤ ENNReal.ofReal C * ENNReal.ofReal ‖v‖)

/-- An Lᵖ estimate on representatives supplies continuity of the induced linear map. -/
@[expose] noncomputable def toLpCLM : V →L[𝕜] Lp E p μ :=
  (f.toLpLinear h).mkContinuous C fun v => by
    change ‖(h v).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hb v)

@[simp] lemma toLpCLM_apply (v : V) :
    f.toLpCLM h hC hb v = (h v).toLp (f v) := rfl

end LinearMap
