import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7d3bdfd08cf78e3d5a0a1b87




-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

/-  Positive real parameters used by the chapter's source-facing smoothing owners. -/

abbrev recovered_0 := Set.Ioi (0 : ℝ)


example : @recovered_0 = @_root_.PosReal := rfl
#print axioms recovered_0
namespace PosReal

/-  The canonical coercion-free bridge from the chapter's positive real parameters to `NNReal`. -/

def recovered_1 (x : PosReal) : NNReal :=
  ⟨x, x.2.le⟩


example : @PosReal.recovered_1 = @_root_.PosReal.toNNReal := rfl
#print axioms PosReal.recovered_1

instance : One PosReal := ⟨1, by simp⟩


instance : Add PosReal := ⟨fun x y ↦ ⟨(x : ℝ) + y, by simpa using add_pos x.2 y.2⟩⟩


instance : Inv PosReal := ⟨fun x ↦ ⟨(x : ℝ)⁻¹, by
  change 0 < ((x : ℝ)⁻¹)
  have hx : 0 < x.1 := x.2
  exact inv_pos.mpr hx⟩⟩


instance : Div PosReal := ⟨fun x y ↦ ⟨(x : ℝ) / y, by simpa using div_pos x.2 y.2⟩⟩


@[simp, norm_cast] theorem recovered_6 : ((1 : PosReal) : ℝ) = 1 := by
  first
  | exact _root_.PosReal.coe_one
  | solve | apply _root_.PosReal.coe_one <;> assumption

#print axioms PosReal.recovered_6

@[simp, norm_cast] theorem recovered_7 (x y : PosReal) : ((x + y : PosReal) : ℝ) = (x : ℝ) + y := by
  first
  | exact _root_.PosReal.coe_add
  | exact _root_.PosReal.coe_add (x := x) (y := y)
  | solve | apply _root_.PosReal.coe_add <;> assumption

#print axioms PosReal.recovered_7

@[simp, norm_cast] theorem recovered_8 (x : PosReal) : ((x⁻¹ : PosReal) : ℝ) = (x : ℝ)⁻¹ := by
  first
  | exact _root_.PosReal.coe_inv
  | exact _root_.PosReal.coe_inv (x := x)
  | solve | apply _root_.PosReal.coe_inv <;> assumption

#print axioms PosReal.recovered_8

@[simp, norm_cast] theorem recovered_9 (x y : PosReal) : ((x / y : PosReal) : ℝ) = (x : ℝ) / y := by
  first
  | exact _root_.PosReal.coe_div
  | exact _root_.PosReal.coe_div (x := x) (y := y)
  | solve | apply _root_.PosReal.coe_div <;> assumption

#print axioms PosReal.recovered_9

@[simp] theorem recovered_10 (x : PosReal) : 0 < (x : ℝ) := by
  first
  | exact _root_.PosReal.coe_pos
  | exact _root_.PosReal.coe_pos (x := x)
  | solve | apply _root_.PosReal.coe_pos <;> assumption

#print axioms PosReal.recovered_10

@[simp] theorem recovered_11 (x : PosReal) : ((PosReal.toNNReal x : NNReal) : ℝ) = x := by
  first
  | exact _root_.PosReal.coe_toNNReal
  | exact _root_.PosReal.coe_toNNReal (x := x)
  | solve | apply _root_.PosReal.coe_toNNReal <;> assumption

#print axioms PosReal.recovered_11
end PosReal

section

variable {E : Type u} [NormedAddCommGroup E]

/- Definition 6.7 is `source-facing`: the chapter already owns the set-valued proximal mapping
`prox[...]`, and Chapter 2 already owns `infimal_convolution` as the canonical pointwise-infimum
operator. The new owner here is the Moreau-envelope value function itself, with the quadratic
kernel as its only primitive auxiliary data. The textbook relation with `prox_{μ f}(x)` is then
recorded through a bridge theorem rather than by introducing a parallel single-valued proximal
operator. Since the textbook Moreau parameter is genuinely positive data, the owner parameter is a
positive real rather than a bare scalar together with a separate proof. -/

/-  The quadratic kernel `ω_μ` used in the Moreau envelope for a positive parameter `μ`:
`ω_μ x = (1 / (2 * μ)) ‖x‖²`, viewed in `EReal`. -/

def recovered_12 (μ : PosReal) : E → EReal :=
  fun x ↦ ((((1 / (2 * μ) : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)


-- Proof sketch: unfold `moreau_quadratic_kernel`; the displayed formula is exactly the defining
-- quadratic penalty.
/-  Evaluating `ω(μ)` at `x` gives `(1 / (2 * μ)) ‖x‖²` in `EReal`. -/

example : @recovered_12 = @_root_.moreau_quadratic_kernel := rfl
#print axioms recovered_12

@[simp] theorem recovered_13 (μ : PosReal) (x : E) :
    ω(μ) x = ((((1 / (2 * μ) : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.moreau_quadratic_kernel_apply
  | exact _root_.moreau_quadratic_kernel_apply (μ := μ) (x := x)
  | solve | apply _root_.moreau_quadratic_kernel_apply <;> assumption

#print axioms recovered_13

def recovered_14 (μ : PosReal) (f : E → EReal) : E → EReal :=
  f □ ω(μ)

/-  Textbook notation for the Moreau envelope with smoothing parameter `μ`. -/

-- Proof sketch: unfold `moreau_envelope` and apply the owner-level formula
-- `infimal_convolution_apply`; the quadratic kernel then expands to the displayed penalty.
/-  Evaluating the Moreau envelope at `x` gives the infimum of its penalized objective over all
points `u`. -/

example : @recovered_14 = @_root_.moreau_envelope := rfl
#print axioms recovered_14

@[simp] theorem recovered_15 (μ : PosReal) (f : E → EReal) (x : E) :
    M[μ, f] x =
      ⨅ u : E, f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.moreau_envelope_apply
  | exact _root_.moreau_envelope_apply (μ := μ) (f := f) (x := x)
  | solve | apply _root_.moreau_envelope_apply <;> assumption

#print axioms recovered_15

lemma recovered_16 {f : E → EReal} {μ : PosReal}
    {x v : E} :
    proximal_objective (((μ : EReal) • f)) x v / ((μ : ℝ) : EReal) =
      f v + ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.scaled_proximal_objective_div_eq_moreau_penalty
  | exact _root_.scaled_proximal_objective_div_eq_moreau_penalty (f := f) (μ := μ) (x := x) (v := v)
  | solve | apply _root_.scaled_proximal_objective_div_eq_moreau_penalty <;> assumption

#print axioms recovered_16

lemma recovered_17 {f : E → EReal} {μ : PosReal} {x u : E}
    (hu : u ∈ prox[((μ : EReal) • f)] x) :
    IsMinOn (fun v : E ↦ f v + ((((1 / (2 * μ) : ℝ) * ‖x - v‖ ^ (2 : ℕ)) : ℝ) : EReal))
      Set.univ u := by
  first
  | exact _root_.isMinOn_moreau_penalty_of_mem_scaled_prox
  | exact _root_.isMinOn_moreau_penalty_of_mem_scaled_prox (f := f) (μ := μ) (x := x) (u := u) (hu := hu)
  | solve | apply _root_.isMinOn_moreau_penalty_of_mem_scaled_prox <;> assumption

#print axioms recovered_17

theorem recovered_18 {f : E → EReal} {μ : PosReal} {x u : E}
    (hu : u ∈ prox[((μ : EReal) • f)] x) :
    M[μ, f] x = f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.moreau_envelope_eq_of_mem_scaled_prox
  | exact _root_.moreau_envelope_eq_of_mem_scaled_prox (f := f) (μ := μ) (x := x) (u := u) (hu := hu)
  | solve | apply _root_.moreau_envelope_eq_of_mem_scaled_prox <;> assumption

#print axioms recovered_18

theorem recovered_19 {f : E → EReal} {μ : PosReal}
    {x u : E} (hprox : prox[((μ : EReal) • f)] x = {u}) :
    M[μ, f] x = f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.moreau_envelope_eq_of_scaled_prox_eq_singleton
  | exact _root_.moreau_envelope_eq_of_scaled_prox_eq_singleton (f := f) (μ := μ) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.moreau_envelope_eq_of_scaled_prox_eq_singleton <;> assumption

#print axioms recovered_19
end


end


end Recovery_F_7d3bdfd08cf78e3d5a0a1b87
