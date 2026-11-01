module

public import ReasLib.Optimization.Proximal.Defs
import Mathlib.Tactic.Ext

@[expose] public section

noncomputable section

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- If two proximal objectives differ by multiplication by a positive scalar and addition of a
finite real constant, then they have the same proximal mapping. -/
public theorem prox_eq_of_proximal_objective_eq_pos_mul_add_const
    {f g : E → EReal} {x y : E} {a c : ℝ} (ha : 0 < a)
    (hobj : ∀ u : E,
      proximal_objective f x u =
        ((a : ℝ) : EReal) * proximal_objective g y u + (c : EReal)) :
    prox[f] x = prox[g] y := by
  have hscale_pos : 0 < ((a : ℝ) : EReal) := by
    exact_mod_cast ha
  have hscale_top : ((a : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hscale_bot : ((a : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have hscale_zero : ((a : ℝ) : EReal) ≠ 0 := by
    exact_mod_cast ha.ne'
  ext u
  rw [mem_proximal_mapping_iff, mem_proximal_mapping_iff, isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hu v
    have huv := hu v
    rw [hobj u, hobj v] at huv
    have huv' :
        (((a : ℝ) : EReal) * proximal_objective g y u) ≤
          (((a : ℝ) : EReal) * proximal_objective g y v) :=
      ((EReal.addLECancellable_coe c).add_le_add_iff_right).mp huv
    have huv'' :
        ((((a : ℝ) : EReal) * proximal_objective g y u) / ((a : ℝ) : EReal)) ≤
          ((((a : ℝ) : EReal) * proximal_objective g y v) / ((a : ℝ) : EReal)) :=
      EReal.monotone_div_right_of_nonneg hscale_pos.le huv'
    rw [mul_comm (((a : ℝ) : EReal)) (proximal_objective g y u),
      mul_comm (((a : ℝ) : EReal)) (proximal_objective g y v)] at huv''
    rw [← EReal.mul_div_right, ← EReal.mul_div_right,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero] at huv''
    exact huv''
  · intro hu v
    have huv' :
        (((a : ℝ) : EReal) * proximal_objective g y u) ≤
          (((a : ℝ) : EReal) * proximal_objective g y v) :=
      mul_le_mul_of_nonneg_left (hu v) hscale_pos.le
    have huv := ((EReal.addLECancellable_coe c).add_le_add_iff_right).mpr huv'
    calc
      proximal_objective f x u = (((a : ℝ) : EReal) * proximal_objective g y u) + (c : EReal) :=
        hobj u
      _ ≤ (((a : ℝ) : EReal) * proximal_objective g y v) + (c : EReal) := huv
      _ = proximal_objective f x v := (hobj v).symm

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]

/-- Adding a finite real constant to an extended-real-valued objective does not change its
proximal mapping. -/
@[simp] public theorem prox_add_const (f : E → EReal) (c : ℝ) :
    prox[fun y : E ↦ f y + (c : EReal)] = prox[f] := by
  funext x
  have hobjective (u : E) :
      proximal_objective (fun y : E ↦ f y + (c : EReal)) x u =
        ((1 : ℝ) : EReal) * proximal_objective f x u + (c : EReal) := by
    simp [proximal_objective, add_assoc, add_left_comm, add_comm]
  simpa using prox_eq_of_proximal_objective_eq_pos_mul_add_const zero_lt_one hobjective

end
