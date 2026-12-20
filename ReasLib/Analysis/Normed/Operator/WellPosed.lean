/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Maps.WellPosed
public import ReasLib.Analysis.Normed.Operator.Compact
public import ReasLib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Well-posed linear operator equations

A continuous linear operator between Banach spaces is well-posed exactly
when it is bijective, equivalently when it has trivial kernel and full
range. For a finite-dimensional real endomorphism, injectivity or
surjectivity alone suffices.

Compact operators between Hilbert spaces with infinite-dimensional range
give ill-posed equations. A finite-dimensional range also gives ill-posedness
when the domain is infinite-dimensional.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

public section

universe u v w

namespace ContinuousLinearMap

section Banach

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] [CompleteSpace H₂]

/-- A bijective continuous linear map between Banach spaces is a homeomorphism. -/
theorem isHomeomorph_of_bijective (K : H₁ →L[𝕜] H₂) (hK : Function.Bijective K) :
    IsHomeomorph K :=
  ⟨K.continuous, K.isOpenMap hK.surjective, hK⟩

/-- For continuous linear operators between Banach spaces, well-posedness is equivalent to
bijectivity. -/
theorem wellPosed_iff_bijective (K : H₁ →L[𝕜] H₂) :
    Function.WellPosed K ↔ Function.Bijective K := by
  constructor
  · intro hK
    exact hK.bijective
  · intro hK
    exact (Function.wellPosed_iff_isHomeomorph K.continuous).2
      (isHomeomorph_of_bijective K hK)

/-- For continuous linear operators between Banach spaces, well-posedness is equivalent to
a trivial kernel and full range. -/
theorem wellPosed_iff_ker_eq_bot_and_range_eq_top (K : H₁ →L[𝕜] H₂) :
    Function.WellPosed K ↔ K.ker = ⊥ ∧ K.range = ⊤ := by
  constructor
  · intro hK
    have hBij : Function.Bijective K := (wellPosed_iff_bijective K).1 hK
    exact ⟨(LinearMap.ker_eq_bot).2 hBij.1, (LinearMap.range_eq_top).2 hBij.2⟩
  · rintro ⟨hKer, hRange⟩
    exact (wellPosed_iff_bijective K).2
      ⟨(LinearMap.ker_eq_bot).1 hKer, (LinearMap.range_eq_top).1 hRange⟩

variable {V : Type w}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous linear endomorphism of a finite-dimensional real normed space is well-posed
exactly when it is injective. -/
theorem wellPosed_iff_injective (K : V →L[ℝ] V) :
    Function.WellPosed K ↔ Function.Injective K := by
  constructor
  · intro hK
    exact hK.injective
  · intro hInj
    have hSurj : Function.Surjective K :=
      (LinearMap.injective_iff_surjective (f := K.toLinearMap)).1 hInj
    let e := LinearEquiv.ofBijective K.toLinearMap ⟨hInj, hSurj⟩
    exact Function.WellPosed.ofIsHomeomorph e.toContinuousLinearEquiv.isHomeomorph

/-- A continuous linear endomorphism of a finite-dimensional real normed space is well-posed
exactly when it is surjective. -/
theorem wellPosed_iff_surjective (K : V →L[ℝ] V) :
    Function.WellPosed K ↔ Function.Surjective K := by
  rw [wellPosed_iff_injective]
  exact LinearMap.injective_iff_surjective (f := K.toLinearMap)

end Banach

section RCLike

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- A compact continuous linear operator between complete inner product spaces with
infinite-dimensional range defines an ill-posed equation because it is not surjective. -/
theorem illPosed_of_compact_of_infiniteDimensional_range
    (K : H₁ →L[𝕜] H₂) (hK : IsCompactOperator K)
    (h_range_inf : ¬ FiniteDimensional 𝕜 K.range) :
    Function.IllPosed K := by
  intro hWellPosed
  exact K.not_surjective_of_compact_of_infiniteDimensional_range hK h_range_inf
    hWellPosed.surjective

end RCLike

section DivisionRing

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [DivisionRing 𝕜]
variable [TopologicalSpace H₁] [AddCommGroup H₁] [Module 𝕜 H₁]
variable [TopologicalSpace H₂] [AddCommGroup H₂] [Module 𝕜 H₂]

/-- A continuous linear operator over a division ring with infinite-dimensional domain and
finite-dimensional range defines an ill-posed equation because it is not injective. -/
theorem illPosed_of_finiteDimensional_range
    (K : H₁ →L[𝕜] H₂)
    (hH₁ : ¬ FiniteDimensional 𝕜 H₁)
    (h_range_fin : FiniteDimensional 𝕜 K.range) :
    Function.IllPosed K := by
  intro hWellPosed
  exact K.not_injective_of_finiteDimensional_range hH₁ h_range_fin hWellPosed.injective

end DivisionRing

end ContinuousLinearMap
