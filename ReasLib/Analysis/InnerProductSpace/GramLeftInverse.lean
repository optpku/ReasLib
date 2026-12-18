/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A smooth left inverse for a full column rank family

For an injective operator from a finite dimensional real inner product
space, the normal equation has a unique solution. The solution operator
is a left inverse. Its adjoint gives a right inverse for the adjoint
equation. Both work for smooth families without any choice of bases.
-/

public section

noncomputable section

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The normal equation operator `(A* A)⁻¹ A*`. Its use as a left inverse
requires injectivity. -/
@[expose] def gramLeftInverse (A : F →L[ℝ] E) : E →L[ℝ] F :=
  ((adjoint A).comp A).inverse.comp (adjoint A)

variable {A : F →L[ℝ] E}

/-- Injectivity makes the Gram endomorphism invertible. -/
theorem gram_isInvertible (hA : Function.Injective A) :
    ((adjoint A).comp A).IsInvertible := by
  let G := (adjoint A).comp A
  have hG : Function.Injective G.toLinearMap := (adjoint_comp_self_injective_iff A).mpr hA
  let e := LinearEquiv.ofBijective G.toLinearMap ⟨hG,LinearMap.surjective_of_injective hG⟩
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

/-- Characterization by the normal equation. -/
theorem gramLeftInverse_eq_iff (hA : Function.Injective A) (g : E) (y : F) :
    A.gramLeftInverse g = y ↔ adjoint A g = adjoint A (A y) :=
  (gram_isInvertible hA).inverse_apply_eq

theorem gramLeftInverse_comp (hA : Function.Injective A) :
    A.gramLeftInverse.comp A = ContinuousLinearMap.id ℝ F :=
  ContinuousLinearMap.ext fun y => (gramLeftInverse_eq_iff hA (A y) y).mpr rfl

theorem adjoint_gramLeftInverse_apply (hA : Function.Injective A) (y : F) :
    adjoint A (adjoint A.gramLeftInverse y) = y := by
  have h := congrArg adjoint (gramLeftInverse_comp hA)
  rw [adjoint_comp,adjoint_id] at h
  exact DFunLike.congr_fun h y

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

/-- The Gram left inverse inherits the differentiability order of the
family of injective operators, including order zero and smoothness. -/
theorem contDiff_gramLeftInverse {B : X → F →L[ℝ] E}
    (hB : ContDiff ℝ n B) (hinj : ∀ x, Function.Injective (B x)) :
    ContDiff ℝ n (fun x => (B x).gramLeftInverse) := by
  have hstar : ContDiff ℝ n (fun x => adjoint (B x)) :=
    (adjoint : (F →L[ℝ] E) ≃ₗᵢ[ℝ] E →L[ℝ] F).contDiff.comp hB
  have hG := hstar.clm_comp hB
  have hi : ContDiff ℝ n (fun x => ((adjoint (B x)).comp (B x)).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (gram_isInvertible (hinj x)).contDiffAt_map_inverse.comp x hG.contDiffAt
  exact hi.clm_comp hstar

/-- A family of solutions of the normal equations is smooth whenever its
coefficients and right-hand data are smooth and the columns are independent. -/
theorem contDiff_of_normal_equation {B : X → F →L[ℝ] E} {g : X → E} {y : X → F}
    (hB : ContDiff ℝ n B) (hg : ContDiff ℝ n g) (hinj : ∀ x, Function.Injective (B x))
    (hy : ∀ x, adjoint (B x) (g x) = adjoint (B x) (B x (y x))) : ContDiff ℝ n y := by
  have he : (fun x => (B x).gramLeftInverse (g x)) = y :=
    funext fun x => (gramLeftInverse_eq_iff (hinj x) _ _).mpr (hy x)
  exact he ▸ (contDiff_gramLeftInverse hB hinj).clm_apply hg

end ContinuousLinearMap
