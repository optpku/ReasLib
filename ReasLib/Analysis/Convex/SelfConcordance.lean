module

public import ReasLib.Analysis.Calculus.DiagonalFDeriv
public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

noncomputable section

namespace ConvexAnalysis

open scoped Gradient

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- The Hessian local norm of `u` for `f` at `x` is the square root of the Hessian quadratic form. -/
@[expose] def hessianLocalNorm (f : E₁ → ℝ) (x u : E₁) : ℝ :=
  Real.sqrt (inner ℝ u (hessian f x u))

namespace HessianLocalNorm

/-- Notation for the Hessian local norm of `u` at `x` for `f`. -/
scoped notation:max "‖" u "‖[" f "; " x "]" => hessianLocalNorm f x u

end HessianLocalNorm

open scoped HessianLocalNorm

/-- `f` is self-concordant with constant `M_f` on the open convex domain `dom`
when `f` is a convex `C³` function on `dom` and the third directional derivative is bounded by
`2 M_f` times the cube of the local Hessian norm. -/
structure IsSelfConcordantOnWith (dom : Set E₁) (Mf : NNReal) (f : E₁ → ℝ) : Prop where
  /-- The domain of definition is open. -/
  isOpen_domain : IsOpen dom
  /-- The objective is three-times continuously differentiable on `dom`. -/
  contDiffOn : ContDiffOn ℝ 3 f dom
  /-- The objective is convex on the domain. -/
  convexOn : ConvexOn ℝ dom f
  /-- The third directional derivative is controlled by the cube of the local Hessian norm. -/
  third_deriv_bound {x : E₁} (hx : x ∈ dom) (u : E₁) :
      |ReasLib.thirdDirectionalFDeriv f x u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ)

/-- Self-concordance on `dom` with constant `M` also holds with any larger constant `M'`. -/
def IsSelfConcordantOnWith.of_le {dom : Set E₁} {M M' : NNReal} {f : E₁ → ℝ}
    (hf : IsSelfConcordantOnWith dom M f) (hMM' : M ≤ M') :
    IsSelfConcordantOnWith dom M' f where
  isOpen_domain := hf.isOpen_domain
  contDiffOn := hf.contDiffOn
  convexOn := hf.convexOn
  third_deriv_bound {x} hx u := by
    have hM : (M : ℝ) ≤ (M' : ℝ) := NNReal.coe_le_coe.mpr hMM'
    have hu : 0 ≤ ‖u‖[f; x] := Real.sqrt_nonneg _
    exact (hf.third_deriv_bound hx u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num))
        (pow_nonneg hu 3))

/-- `f` is self-concordant on `dom` when it is self-concordant with some nonnegative constant. -/
abbrev IsSelfConcordantOn (dom : Set E₁) (f : E₁ → ℝ) : Prop :=
  ∃ Mf : NNReal, IsSelfConcordantOnWith dom Mf f

/-- `f` is standard self-concordant on `dom` when the self-concordance constant is `1`. -/
abbrev IsStandardSelfConcordantOn (dom : Set E₁) (f : E₁ → ℝ) : Prop :=
  IsSelfConcordantOnWith dom 1 f

/-- A standard self-concordant function `F` is a `ν`-self-concordant barrier
for `dom` when, for every `x ∈ dom`, every direction `u` satisfies the barrier inequality
`2 ⟪∇F(x), u⟫ - ⟪u, ∇²F(x)u⟫ ≤ ν`. -/
structure IsSelfConcordantBarrierOnWith (dom : Set E₁) (ν : NNReal) (F : E₁ → ℝ) : Prop where
  /-- A self-concordant barrier is standard self-concordant on its open convex domain. -/
  toIsStandardSelfConcordantOn : IsStandardSelfConcordantOn dom F
  /-- The barrier parameter bounds the gradient term by the Hessian quadratic form at each point
  of the domain. -/
  barrier_parameter_bound {x : E₁} (hx : x ∈ dom) (u : E₁) :
      2 * inner ℝ (∇ F x) u - inner ℝ u (hessian F x u) ≤ (ν : ℝ)

/-- A self-concordant barrier with parameter `ν` on `dom` also has any larger
barrier parameter `ν'` on the same domain. -/
def IsSelfConcordantBarrierOnWith.of_le {dom : Set E₁} {ν ν' : NNReal} {F : E₁ → ℝ}
    (hF : IsSelfConcordantBarrierOnWith dom ν F) (hν : ν ≤ ν') :
    IsSelfConcordantBarrierOnWith dom ν' F where
  toIsStandardSelfConcordantOn := hF.toIsStandardSelfConcordantOn
  barrier_parameter_bound hx u :=
    (hF.barrier_parameter_bound hx u).trans (NNReal.coe_le_coe.mpr hν)

end ConvexAnalysis

/-- The self-concordance coefficient associated with strong convexity modulus `σ₂` and
Hessian Lipschitz bound `L₃` is the nonnegative part of `L₃ / (2 σ₂ √σ₂)`. -/
@[expose] def strongConvexSelfConcordanceConstant (σ2 : ℝ) (L3 : NNReal) : NNReal :=
  Real.toNNReal ((L3 : ℝ) / (2 * σ2 * Real.sqrt σ2))

/-- For a positive modulus `σ₂`, the real value of the self-concordance coefficient is
`L₃ / (2 σ₂ √σ₂)`. -/
theorem coe_strongConvexSelfConcordanceConstant
    {σ2 : ℝ} {L3 : NNReal} (hσ2 : 0 < σ2) :
    (strongConvexSelfConcordanceConstant σ2 L3 : ℝ) =
      (L3 : ℝ) / (2 * σ2 * Real.sqrt σ2) := by
  have hnonneg : 0 ≤ (L3 : ℝ) / (2 * σ2 * Real.sqrt σ2) := by
    positivity
  exact Real.coe_toNNReal _ hnonneg

/-- For a positive modulus `σ₂`, twice the real self-concordance coefficient is
`L₃ / (σ₂ √σ₂)`. -/
theorem two_mul_coe_strongConvexSelfConcordanceConstant
    {σ2 : ℝ} {L3 : NNReal} (hσ2 : 0 < σ2) :
    2 * (strongConvexSelfConcordanceConstant σ2 L3 : ℝ) =
      (L3 : ℝ) / (σ2 * Real.sqrt σ2) := by
  rw [coe_strongConvexSelfConcordanceConstant hσ2]
  have hsqrt : Real.sqrt σ2 ≠ 0 := Real.sqrt_ne_zero'.2 hσ2
  field_simp [hσ2.ne', hsqrt]
