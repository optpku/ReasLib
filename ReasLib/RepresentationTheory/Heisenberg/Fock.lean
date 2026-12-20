/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.RepresentationTheory.Heisenberg.Basic
import ReasLib.GroupTheory.Unitary.HermitianForm

/-! # The Heisenberg action on the Fock space of polynomials -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section

open Matrix Complex MvPolynomial
variable {ι : Type*} [Fintype ι] (ε : ι → ℤˣ) (x : ι → ℂ) (a b : ι)

/-- For signs ε, the Heisenberg datum on ℂ^ι given by the continuous unit-modulus bicharacter
β(x,y) = exp((y*εx − x*εy)/2) = exp(i Im y*εx). -/
def realHeis : Heisenberg (ι → ℂ) where
  β x y := ((star y ⬝ᵥ signMatrix ε *ᵥ x - star x ⬝ᵥ signMatrix ε *ᵥ y) / 2).exp
  add_left x z y := by
    rw [← Complex.exp_add, mulVec_add, star_add, dotProduct_add, add_dotProduct]
    congr 1
    ring
  add_right x y z := by
    rw [← Complex.exp_add, mulVec_add, star_add, dotProduct_add, add_dotProduct]
    congr 1
    ring
  self_eq_one x := by simp
  norm_eq_one x y := by
    simp [signMatrix, dotProduct]
    grind
  cont := by fun_prop

/-- The function on ℂ^ι sending x to exp(−|x|²/2). -/
def realVac := (-(star x ⬝ᵥ x) / 2).exp

/-- The diagonal complex matrix P₊ with entry 1 where ε_i = 1 and 0 elsewhere; for −ε it is the
projection P₋ on the negative coordinates. -/
def posProj := diagonal fun i ↦ ite (ε i = 1) (1 : ℂ) 0

/-- For signs ε and x in ℂ^ι, the vector whose i-th coordinate is the conjugate of xᵢ if εᵢ = 1
and xᵢ otherwise. -/
def holCoord := (1 + (posProj ε).mulVecBilin ℝ ℝ * ((starL' ℝ).1.1 - 1)).toContinuousLinearMap

lemma holCoord_eq : holCoord ε x = fun i ↦
  ite (ε i = 1) (star x i) (x i) := by aesop (add simp [holCoord, posProj])

/-- For signs ε and index a, the linear operator on complex polynomials: multiplication by X_a
if ε_a = 1, otherwise −∂/∂X_a. -/
def raiseOp := ite (ε a = 1) (.mulLeft ℂ (X a)) (-(pderiv a).1)

/-- For signs ε and index a, the linear operator on complex polynomials: ∂/∂X_a if ε_a = 1,
otherwise multiplication by X_a. -/
def lowerOp := ite (ε a = 1) (pderiv a).1 (.mulLeft ℂ (X a))

/-- For indices a, b, the composite A_a∘B_b on polynomials, with A_a = X_a or −∂_a and B_b = ∂_b
or X_b according as the sign is positive or negative. -/
def glOp := raiseOp ε a * lowerOp ε b

/-- For signs ε, the complex-linear map from ι×ι matrices to operators on polynomials, u ↦
Σ_{a,b} u_{ab} A_a B_b. -/
def weilDeriv := ∑ a, ∑ b, (entryLinearMap ℂ ℂ a b).smulRight (glOp ε a b)

/-- With ζ = `holCoord` ε, for x in ℂ^ι the operator Σᵢ (conj(ζᵢ(x))·Xᵢ − ζᵢ(x)·∂/∂Xᵢ) on complex
polynomials. -/
def heisDeriv := ∑ i, (x i • raiseOp ε i - star (x i * ε i) • lowerOp ε i)
