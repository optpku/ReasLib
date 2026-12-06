/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian

/-!
# The Hessian on a real Hilbert space

The Hessian is the bounded operator representing the bilinear second Fréchet derivative
under the Fréchet–Riesz correspondence. It is self-adjoint at a point if the second
derivative is symmetric there or if the functional is `C²` there.
-/

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-
vogel | Chap02.Definition_2_40 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_40.Hessian
The Hessian of `J` at `f` is the bounded operator representing the bilinear second
Fréchet derivative via the Fréchet–Riesz theorem.
-/
#check (_root_.hessian : (H → ℝ) → H → H →L[ℝ] H)

#check (_root_.hessian_eq_continuousLinearMapOfBilin : ∀ (J : H → ℝ) (f : H),
  hessian J f = InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ J) f))

/- Pairing `hessian J f` with two directions evaluates the bilinear second Fréchet derivative. -/
#check (_root_.hessian_inner : ∀ (J : H → ℝ) (f h k : H),
  inner ℝ (hessian J f h) k = fderiv ℝ (fderiv ℝ J) f h k)

/-
Symmetry of the bilinear second derivative gives symmetry of the representing operator
under the real inner product, hence self-adjointness.
-/
#check (_root_.hessian_isSelfAdjoint_of_isSymmSndFDerivAt :
  ∀ (J : H → ℝ) (f : H), IsSymmSndFDerivAt ℝ J f → IsSelfAdjoint (hessian J f))

#check (@_root_.hessian_isSelfAdjoint H _ _ _ :
  ∀ {J : H → ℝ} {f : H}, ContDiffAt ℝ 2 J f → IsSelfAdjoint (hessian J f))

/-- A `C²` functional has self-adjoint Hessian at each point. -/
theorem hessian_isSelfAdjoint_of_contDiffAt
    (J : H → ℝ) (f : H) (hJ : ContDiffAt ℝ 2 J f) :
    IsSelfAdjoint (hessian J f) := by
  exact _root_.hessian_isSelfAdjoint hJ
