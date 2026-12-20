/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Convolution
public import ReasLib.Analysis.Convex.Conjugate.Concave.Convolution
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Analysis.Convex.LinearImage
import ReasLib.LinearAlgebra.FinAppend
import Mathlib.Tactic.Push

/-!
# Coordinate adjoints of bifunction convolutions

For a fixed dual decision vector, the negative Fenchel conjugate of each decision slice
has effective domain equal to the primal parameter domain. It is convex as a function of
the parameter when the bifunction is jointly convex and avoids negative infinity.

For jointly convex, fiberwise proper bifunctions whose primal parameter domains have
intersecting intrinsic interiors, the coordinate adjoint of their second-variable infimal
convolution is the second-variable supremum convolution of their coordinate adjoints.
-/

@[expose] public section

open scoped Matrix
open ERealConvex

namespace Bifunction

/-- Supremum convolution of two bifunctions in their second variable, using concave
extended-real addition within each decision slice. -/
noncomputable def supConvolutionInSecond {U X : Type*} [Sub X]
    (G H : U → X → EReal) (p : U) (q : X) : EReal :=
  supConvolution (G p) (H p) q

private theorem neg_sliceConjugate_eq_iInf {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    -fenchelConjugate (F u) xStar =
      ⨅ x : Fin n → ℝ, F u x - ((x ⬝ᵥ xStar : ℝ) : EReal) := by
  rw [ERealConvex.fenchelConjugate_eq_neg_iInf, neg_neg]

/-- The effective domain of the negative frozen slice conjugate is the parameter domain:
the tilted infimum is below positive infinity exactly when the slice has a non-top value. -/
theorem effectiveDomain_neg_sliceConjugate {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (xStar : Fin n → ℝ) :
    effectiveDomain (Set.univ : Set (Fin m → ℝ)) (fun u => -fenchelConjugate (F u) xStar) =
      bifunctionDom F := by
  ext u
  simp only [effectiveDomain_eq, Set.mem_ofPred_eq, Set.mem_univ, true_and, bifunctionDom]
  change -fenchelConjugate (F u) xStar < ⊤ ↔ _
  rw [neg_sliceConjugate_eq_iInf, iInf_lt_iff]
  apply exists_congr
  intro x
  cases h : F u x with
  | bot => simp [h]
  | top => simp [h]
  | coe r => simp [h, ← EReal.coe_sub]

/-- For a jointly convex bifunction that avoids bottom, the negative of the slice
Fenchel conjugate at a fixed dual decision vector is convex in the parameter. -/
theorem convexFunction_neg_sliceConjugate {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hconv : ConvexBifunction F) (hbot : ∀ u x, F u x ≠ ⊥)
    (xStar : Fin n → ℝ) :
    ConvexFunction (fun u : Fin m → ℝ => -fenchelConjugate (F u) xStar) := by
  let U := Fin m → ℝ
  let X := Fin n → ℝ
  let e : (U × X) ≃ₗ[ℝ] (Fin (m + n) → ℝ) := Fin.appendLinearEquiv m n
  let π : U × X →ₗ[ℝ] U := LinearMap.fst ℝ U X
  let η : Module.Dual ℝ (U × X) :=
    ((dotProductBilin ℝ ℝ).flip xStar).comp (LinearMap.snd ℝ U X)
  let H : U × X → EReal := fun p => F p.1 p.2 - (η p : EReal)
  have hc : is_convex_function (fun p : U × X => F p.1 p.2) := by
    have hgraph := (convexFunctionOn_univ_iff_is_convex_function _).1 hconv
    have h := is_convex_function_precompose_affineMap hgraph e.toLinearMap.toAffineMap
    change is_convex_function (fun p : U × X =>
      bifunctionGraphFunction F (Fin.append p.1 p.2)) at h
    have hval (p : U × X) : bifunctionGraphFunction F (Fin.append p.1 p.2) = F p.1 p.2 := by
      simp [bifunctionGraphFunction]
    simpa only [hval] using h
  have ht : is_convex_function H :=
    is_convex_function_sub_pairing _ η hc (fun p => hbot p.1 p.2)
  have heq : fiberInfimum π H = fun u => -fenchelConjugate (F u) xStar := by
    funext u
    rw [fiberInfimum_apply, neg_sliceConjugate_eq_iInf, ← sInf_range]
    congr 1
    ext r
    constructor
    · rintro ⟨⟨v, x⟩, hv, rfl⟩
      change v = u at hv
      subst v
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(u, x), rfl, rfl⟩
  apply (convexFunctionOn_univ_iff_is_convex_function _).2
  rw [← heq]
  exact is_convex_function_fiberInfimum_linearMap π ht

private theorem properConvex_neg_sliceConjugate_of_ne_bot
    {m n : Nat} (F : FiberwiseProperConvexBifunction m n)
    (hconv : ConvexBifunction F.toFun) (xStar : Fin n → ℝ)
    (hneBot : ∀ u : Fin m → ℝ, -fenchelConjugate (F.toFun u) xStar ≠ (⊥ : EReal)) :
    ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ))
      (fun u => -fenchelConjugate (F.toFun u) xStar) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [ConvexFunction] using convexFunction_neg_sliceConjugate F.toFun hconv F.proper.1 xStar
  · obtain ⟨u, x, hx⟩ := F.proper.2
    have huDom : u ∈ bifunctionDom F.toFun := ⟨x, hx⟩
    have huEff :
        u ∈ effectiveDomain (Set.univ : Set (Fin m → ℝ))
          (fun v => -fenchelConjugate (F.toFun v) xStar) := by
      rw [effectiveDomain_neg_sliceConjugate F.toFun xStar]
      exact huDom
    exact (nonempty_epigraph_iff_nonempty_effectiveDomain
      (S := (Set.univ : Set (Fin m → ℝ)))
      (f := fun v => -fenchelConjugate (F.toFun v) xStar)).2 ⟨u, huEff⟩
  · intro u _
    exact hneBot u

/-- If the primal parameter domains have intersecting intrinsic interiors,
the coordinate adjoint of the second-variable infimal convolution is the
second-variable supremum convolution of the coordinate adjoints. Both
bifunctions are globally proper and jointly convex. -/
theorem adjointCoord_infimalConvolution {m n : Nat}
    (F₁ F₂ : FiberwiseProperConvexBifunction m n)
    (hconv₁ : ConvexBifunction F₁.toFun)
    (hconv₂ : ConvexBifunction F₂.toFun)
    (hri :
      (intrinsicInterior ℝ (bifunctionDom F₁.toFun) ∩
          intrinsicInterior ℝ (bifunctionDom F₂.toFun)).Nonempty) :
    adjointCoord (bifunctionInfimalConvolution F₁ F₂) =
      supConvolutionInSecond
        (adjointCoord F₁.toFun) (adjointCoord F₂.toFun) :=
  by
    funext xStar uStar
    let g₁ : (Fin m → ℝ) → EReal := fun u => fenchelConjugate (F₁.toFun u) xStar
    let g₂ : (Fin m → ℝ) → EReal := fun u => fenchelConjugate (F₂.toFun u) xStar
    have hSlice :
        (fun u => fenchelConjugate (bifunctionInfimalConvolution F₁ F₂ u) xStar) =
          (fun u => g₁ u + g₂ u) := by
      funext u
      exact fenchelConjugate_infimalConvolution_slice F₁ F₂ u xStar
    rw [adjointCoord_eq_concaveConjugate_pairing, hSlice]
    change concaveConjugate (fun u => g₁ u + g₂ u) uStar =
      ⨆ v : Fin m → ℝ,
        EReal.concaveAdd (adjointCoord F₁.toFun xStar (uStar - v))
          (adjointCoord F₂.toFun xStar v)
    simp_rw [adjointCoord_eq_concaveConjugate_pairing]
    change concaveConjugate (fun u => g₁ u + g₂ u) uStar =
      ⨆ v : Fin m → ℝ,
        EReal.concaveAdd (concaveConjugate g₁ (uStar - v)) (concaveConjugate g₂ v)
    have hconvF₁ : ConvexFunction (fun u : Fin m → ℝ => -g₁ u) := by
      simpa [g₁] using convexFunction_neg_sliceConjugate F₁.toFun hconv₁ F₁.proper.1 xStar
    have hconvF₂ : ConvexFunction (fun u : Fin m → ℝ => -g₂ u) := by
      simpa [g₂] using convexFunction_neg_sliceConjugate F₂.toFun hconv₂ F₂.proper.1 xStar
    have hri' :
        (intrinsicInterior ℝ
            (effectiveDomain (Set.univ : Set (Fin m → ℝ)) (fun u => -g₁ u)) ∩
          intrinsicInterior ℝ
            (effectiveDomain (Set.univ : Set (Fin m → ℝ)) (fun u => -g₂ u))).Nonempty := by
      simpa [g₁, g₂, effectiveDomain_neg_sliceConjugate]
        using hri
    by_cases hne₁ : ∀ u : Fin m → ℝ, -g₁ u ≠ (⊥ : EReal)
    · have hf₁ :
          ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun u => -g₁ u) := by
        simpa [g₁] using
          properConvex_neg_sliceConjugate_of_ne_bot F₁ hconv₁ xStar
            (by simpa [g₁] using hne₁)
      by_cases hne₂ : ∀ u : Fin m → ℝ, -g₂ u ≠ (⊥ : EReal)
      · have hf₂ :
            ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun u => -g₂ u) := by
          simpa [g₂] using
            properConvex_neg_sliceConjugate_of_ne_bot F₂ hconv₂ xStar
              (by simpa [g₂] using hne₂)
        exact concaveConjugate_add_eq_supConvolution g₁ g₂ hf₁ hf₂ hri' uStar
      · push_neg at hne₂
        rcases hri' with ⟨u₀, hu₁, hu₂⟩
        have himproper₂ :
            ImproperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun u => -g₂ u) := by
          refine ⟨by simpa [ConvexFunction] using hconvF₂, ?_⟩
          intro hp
          rcases hne₂ with ⟨u, hu⟩
          exact hp.2.2 u (by simp) hu
        have hu₂ri :
            u₀ ∈ euclideanRelativeInterior_fin m
              (effectiveDomain (Set.univ : Set (Fin m → ℝ)) (fun u => -g₂ u)) := by
          rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
          exact hu₂
        have hbot₂ : -g₂ u₀ = (⊥ : EReal) :=
          improperConvexFunctionOn_eq_bot_on_intrinsicInterior_fin himproper₂ hu₂
        have hg₂Top : g₂ u₀ = (⊤ : EReal) := (EReal.neg_eq_bot_iff).1 hbot₂
        have hg₁NeBot : g₁ u₀ ≠ (⊥ : EReal) := by
          have huEff :
              u₀ ∈ effectiveDomain (Set.univ : Set (Fin m → ℝ)) (fun u => -g₁ u) :=
            intrinsicInterior_subset hu₁
          intro hg₁Bot
          have : -g₁ u₀ = (⊤ : EReal) := by simp [hg₁Bot]
          exact (lt_top_iff_ne_top.1 (by simpa [effectiveDomain_eq] using huEff)) this
        have hsumTop : g₁ u₀ + g₂ u₀ = (⊤ : EReal) := by
          rw [hg₂Top]
          exact EReal.add_top_of_ne_bot hg₁NeBot
        rw [concaveConjugate_eq_bot_of_neg_value_eq_bot
          (fun u => g₁ u + g₂ u) u₀ (by simp [hsumTop]) uStar]
        symm
        rw [iSup_eq_bot]
        intro v
        have hrightBot : concaveConjugate g₂ v = (⊥ : EReal) :=
          concaveConjugate_eq_bot_of_neg_value_eq_bot g₂ u₀ hbot₂ v
        have hleftNeTop : concaveConjugate g₁ (uStar - v) ≠ (⊤ : EReal) :=
          concaveConjugate_ne_top_of_value_ne_bot g₁ u₀ hg₁NeBot (uStar - v)
        rw [hrightBot]
        exact EReal.concaveAdd_bot_right_of_ne_top _ hleftNeTop
    · push_neg at hne₁
      rcases hri' with ⟨u₀, hu₁, hu₂⟩
      have himproper₁ :
          ImproperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun u => -g₁ u) := by
        refine ⟨by simpa [ConvexFunction] using hconvF₁, ?_⟩
        intro hp
        rcases hne₁ with ⟨u, hu⟩
        exact hp.2.2 u (by simp) hu
      have hu₁ri :
          u₀ ∈ euclideanRelativeInterior_fin m
            (effectiveDomain (Set.univ : Set (Fin m → ℝ)) (fun u => -g₁ u)) := by
        rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
        exact hu₁
      have hbot₁ : -g₁ u₀ = (⊥ : EReal) :=
        improperConvexFunctionOn_eq_bot_on_intrinsicInterior_fin himproper₁ hu₁
      have hg₁Top : g₁ u₀ = (⊤ : EReal) := (EReal.neg_eq_bot_iff).1 hbot₁
      have hg₂NeBot : g₂ u₀ ≠ (⊥ : EReal) := by
        have huEff :
            u₀ ∈ effectiveDomain (Set.univ : Set (Fin m → ℝ)) (fun u => -g₂ u) :=
          intrinsicInterior_subset hu₂
        intro hg₂Bot
        have : -g₂ u₀ = (⊤ : EReal) := by simp [hg₂Bot]
        exact (lt_top_iff_ne_top.1 (by simpa [effectiveDomain_eq] using huEff)) this
      have hsumTop : g₁ u₀ + g₂ u₀ = (⊤ : EReal) := by
        rw [hg₁Top]
        exact EReal.top_add_of_ne_bot hg₂NeBot
      rw [concaveConjugate_eq_bot_of_neg_value_eq_bot
        (fun u => g₁ u + g₂ u) u₀ (by simp [hsumTop]) uStar]
      symm
      rw [iSup_eq_bot]
      intro v
      have hleftBot : concaveConjugate g₁ (uStar - v) = (⊥ : EReal) :=
        concaveConjugate_eq_bot_of_neg_value_eq_bot g₁ u₀ hbot₁ (uStar - v)
      have hrightNeTop : concaveConjugate g₂ v ≠ (⊤ : EReal) :=
        concaveConjugate_ne_top_of_value_ne_bot g₂ u₀ hg₂NeBot v
      rw [hleftBot]
      exact EReal.concaveAdd_bot_left_of_ne_top _ hrightNeTop

end Bifunction
