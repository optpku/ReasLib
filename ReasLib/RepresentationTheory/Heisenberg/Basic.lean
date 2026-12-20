/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Continuous Heisenberg representations, vacuum functions and multipliers -/

@[expose] public noncomputable section

open MeasureTheory

open ComplexConjugate

section
variable (W) [AddCommGroup W] [TopologicalSpace W]

/-- A continuous function β on W × W, W a topological abelian group, with values of modulus one,
multiplicative in each variable, and β(x,x) = 1. -/
structure Heisenberg where
  β : W → W → ℂ
  add_left x x' y : β (x + x') y = β x y * β x' y
  add_right x y y' : β x (y + y') = β x y * β x y'
  self_eq_one x : β x x = 1
  norm_eq_one x y : ‖β x y‖ = 1
  cont : Continuous fun p : W × W ↦ β p.1 p.2

namespace Heisenberg

variable {W} [MeasurableSpace W] (H) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

/-- A family of linear isometries ρ(x), x in W, of a complex normed space, strongly continuous,
with ρ(0) = 1 and ρ(x)ρ(y) = β(x,y)ρ(x+y). -/
structure Rep X [NormedAddCommGroup X] [NormedSpace ℂ X] where
  ρ : W → X →L[ℂ] X
  mul x y v : ρ x (ρ y v) = β H x y • ρ (x + y) v
  norm_map x v : ‖ρ x v‖ = ‖v‖
  cont : Continuous fun p : W × X ↦ ρ p.1 p.2

/-- The function e: W → ℂ is a vacuum for β and μ: continuous, integrable, even, real-valued,
e(0) = 1, and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x). -/
class IsVacuum where
  cont : Continuous e
  apply_zero : e 0 = 1
  apply_neg x : e (-x) = e x
  conj_apply x : conj (e x) = e x
  twisted_conv y x : ∫ z, e z * (β H z y * (β H (z + y) x * e (x - (z + y)))) ∂μ = e y * e x
  integrable : Integrable e μ

/-- The action of G on W preserves β and μ, and a continuous multiplier Δ: G → ℂ has Δ(1) = 1,
Δ(g⁻¹) = conj Δ(g), Δ(g)Δ(h)Δ((gh)⁻¹) ∬ e(hx)e(ghy)β(x,y)e(x+y) = c(g,h). -/
structure MultiplierAction G [Group G] [TopologicalSpace G] [DistribMulAction G W] (c : G →
  G → ℂ := 1) where
  beta_smul (g : G) (x y : W) : β H (g • x) (g • y) = β H x y
  measurePreserving (g : G) : MeasurePreserving (g • ·) μ μ
  Δ : G → ℂ
  continuous_delta : Continuous Δ
  Δ_one : Δ 1 = 1
  Δ_inv g : Δ g⁻¹ = conj (Δ g)
  cocycle g h : Δ g * Δ h * Δ (g * h)⁻¹ *
    ∫ x, ∫ y, e (h • x) * e ((g * h) • y) * β H x y * e (x + y) ∂μ ∂μ = c g h

end Heisenberg

end

attribute [simp] Heisenberg.norm_eq_one Heisenberg.self_eq_one Heisenberg.Rep.norm_map
  Heisenberg.Rep.mul Heisenberg.MultiplierAction.Δ_one Heisenberg.MultiplierAction.Δ_inv

attribute [fun_prop] Heisenberg.cont Heisenberg.Rep.cont

variable {W} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} {X} [NormedAddCommGroup X]
  [NormedSpace ℂ X] (R : H.Rep X) (x y w) {_ : MeasurableSpace W} {μ e}

namespace Heisenberg

@[simp] lemma β_ne_zero : H.β x y ≠ 0 := by simp [← norm_pos_iff]

@[simp] lemma β_zero_left : H.β 0 y = 1 := by simpa using H.2 0 0 y

@[simp] lemma β_mul_β : H.β x y * H.β y x = 1 := by simpa [↓H.2, H.3] using H.4 (x + y)

@[simp] lemma β_zero_right : H.β y 0 = 1 := by simpa using H.3 y 0 0

@[simp] lemma β_neg_left : H.β (-x) y = H.β y x := inv_unique (by simp [← H.2]) (β_mul_β ..)

@[simp] lemma β_neg_right : H.β x (-y) = H.β y x := by rw [← β_neg_left, neg_neg]

@[simp] lemma conj_β : starRingEnd ℂ (H.β x y) = H.β y x := by simp [← Complex.inv_eq_conj, field]

@[simp] lemma Rep.rho_zero_apply : R.ρ 0 w = w := eq_of_norm_sub_eq_zero (by simp [← R.3 0])

lemma IsVacuum.integral_norm_sq_eq_one (he :
  H.IsVacuum μ e) : ∫ x, ‖e x‖ ^ 2 ∂μ = 1 := by simpa [he.2, he.3, he.4,
  ← Complex.ofReal_inj, ← integral_complex_ofReal, ← Complex.mul_conj'] using he.5 0 0

lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) : ‖e x‖ ≤ 1 := by simpa [he.3, ← sq,
  he.integral_norm_sq_eq_one] using (he.5 x x ▸ MeasureTheory.norm_integral_le_integral_norm _ :)

end Heisenberg

variable {W : _} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} [MeasurableSpace W] {μ e
  X : _} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X) {G} [Group G] [TopologicalSpace G]
  [DistribMulAction G W] [ContinuousSMul G W] {c} (A : H.MultiplierAction μ e G c)

/-- For a Heisenberg representation ρ, an action A of G on W preserving β, and g in G, the
Heisenberg representation x ↦ ρ(gx) on the same space. -/
@[simps] def Heisenberg.Rep.moveBy (g : G) : H.Rep X :=
  ⟨(R.ρ <| g • ·), by simp [A.1], by simp, by fun_prop⟩

@[simp] lemma Heisenberg.Rep.moveBy_one : R.moveBy A 1 = R := by simp [moveBy]

end
