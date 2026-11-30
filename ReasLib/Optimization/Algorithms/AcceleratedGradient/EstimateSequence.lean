module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ReasLib.Optimization

/-- A weighted model upper bound for `(denom / 4) * y` and a bound `d ≤ D` on
the prox value give an upper bound on `y` when `denom`, `L` and `σ` are positive. -/
public theorem objective_le_of_weighted_model_bound {denom y L σ d D model : ℝ}
    (hdenom : 0 < denom) (hL : 0 < L) (hσ : 0 < σ)
    (hmodel : (denom / 4) * y ≤ (L / σ) * d + model / 2)
    (hd : d ≤ D) :
    y ≤ (4 * L * D) / (σ * denom) + (2 / denom) * model := by
  have hupper := hmodel.trans
    (add_le_add (mul_le_mul_of_nonneg_left hd (div_nonneg hL.le hσ.le)) le_rfl)
  calc
    y = (4 / denom) * ((denom / 4) * y) := by field_simp [hdenom.ne']
    _ ≤ (4 / denom) * ((L / σ) * D + model / 2) :=
      mul_le_mul_of_nonneg_left hupper (div_nonneg (by norm_num) hdenom.le)
    _ = _ := by field_simp [hdenom.ne', hσ.ne'] <;> ring

end ReasLib.Optimization
