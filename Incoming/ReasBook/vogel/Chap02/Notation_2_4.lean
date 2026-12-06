/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Applications.Tikhonov.Quadratic

/-!
# Quadratic Tikhonov notation

This module records the notation for the quadratic Tikhonov objective and the set of its
minimizers on a prescribed constraint set.
-/

public section

universe u v

namespace ContinuousLinearMap

scoped notation "T[" K ", " L "]_" α "(" f "; " g ")" =>
  ContinuousLinearMap.tikhonovFunctional K L g α f

scoped notation "R[" K ", " L ", " C "]_" α "(" g ")" =>
  ContinuousLinearMap.tikhonovMinimizers K L C g α

/- vogel | Chap02.Notation_2_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Notation_2_4
Notation 2.4.3-extra-1 (1). The quadratic Tikhonov functional
`T_α(f; g) = ‖K f - g‖ ^ 2 / 2 + α * inner ℝ (L f) f`. The source later uses this
notation in the regime `0 < α`.
-/
#check (@_root_.ContinuousLinearMap.tikhonovFunctional :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂],
    (H₁ →L[ℝ] H₂) → (H₁ →L[ℝ] H₁) → H₂ → ℝ → H₁ → ℝ)

#check (@_root_.ContinuousLinearMap.tikhonovFunctional_eq_generalizedTikhonovFunctional :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (g : H₂) (α : ℝ),
    K.tikhonovFunctional L g α =
      K.generalizedTikhonovFunctional g
        (fun p : H₂ × H₂ ↦ ‖p.1 - p.2‖ ^ 2 / 2)
        (fun f ↦ inner ℝ (L f) f)
        α)

#check (@_root_.ContinuousLinearMap.tikhonovFunctional_def :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (g : H₂) (α : ℝ) (f : H₁),
    T[K, L]_α(f; g) = ‖K f - g‖ ^ 2 / 2 + α * inner ℝ (L f) f)

/- Notation 2.4.3-extra-1 (2). The source notation `R_α(g)` is represented by
the set of points satisfying the predicate that `f ∈ C` and
`IsMinOn (K.tikhonovFunctional L g α) C f`. The source later uses this notation
in the regime `0 < α`.
-/
#check (@_root_.ContinuousLinearMap.IsTikhonovMinimizer :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂],
    (H₁ →L[ℝ] H₂) → (H₁ →L[ℝ] H₁) → Set H₁ → H₂ → ℝ → H₁ → Prop)

#check (@_root_.ContinuousLinearMap.tikhonovMinimizers :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂],
    (H₁ →L[ℝ] H₂) → (H₁ →L[ℝ] H₁) → Set H₁ → H₂ → ℝ → Set H₁)

#check (@_root_.ContinuousLinearMap.IsTikhonovMinimizer.ofMemAndIsMinOn :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {L : H₁ →L[ℝ] H₁} {C : Set H₁} {g : H₂} {α : ℝ}
    {f : H₁},
    f ∈ C → IsMinOn (K.tikhonovFunctional L g α) C f → K.IsTikhonovMinimizer L C g α f)

#check (@_root_.ContinuousLinearMap.IsTikhonovMinimizer.mem :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {L : H₁ →L[ℝ] H₁} {C : Set H₁} {g : H₂} {α : ℝ}
    {f : H₁}, K.IsTikhonovMinimizer L C g α f → f ∈ C)

#check (@_root_.ContinuousLinearMap.IsTikhonovMinimizer.isMinOn :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {L : H₁ →L[ℝ] H₁} {C : Set H₁} {g : H₂} {α : ℝ}
    {f : H₁}, K.IsTikhonovMinimizer L C g α f → IsMinOn (K.tikhonovFunctional L g α) C f)

#check (@_root_.ContinuousLinearMap.mem_tikhonovMinimizers_iff :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (C : Set H₁) (g : H₂) (α : ℝ) (f : H₁),
    f ∈ R[K, L, C]_α(g) ↔ K.IsTikhonovMinimizer L C g α f)

#check (@_root_.ContinuousLinearMap.mem_tikhonovMinimizers_iff_mem_and_isMinOn :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (C : Set H₁) (g : H₂) (α : ℝ) (f : H₁),
    f ∈ R[K, L, C]_α(g) ↔ f ∈ C ∧ IsMinOn (fun x ↦ T[K, L]_α(x; g)) C f)

#check (@_root_.ContinuousLinearMap.isTikhonovMinimizer_iff :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁) (C : Set H₁) (g : H₂) (α : ℝ) (f : H₁),
    K.IsTikhonovMinimizer L C g α f ↔
      f ∈ C ∧ IsMinOn (K.tikhonovFunctional L g α) C f)

end ContinuousLinearMap
