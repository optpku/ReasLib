/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Concave.Biconjugate
public import ReasLib.Analysis.Convex.Conjugate.Sum
public import ReasLib.Data.EReal.Operations
import ReasLib.Analysis.Convex.Conjugate.AdjointImage
import ReasLib.Data.EReal.Supremum
import ReasLib.Order.CompleteLattice.Neg

/-!
# Supremum convolution and concave conjugacy

`ERealConvex.supConvolution` takes the supremum over all decompositions of
a vector into two summands, using extended-real addition in which positive
infinity is absorbing.

`ERealConvex.concaveConjugate_add_eq_supConvolution` identifies the concave
conjugate of a pointwise sum with the supremum convolution of the two concave
conjugates. The identity applies when the negatives are proper convex functions
and their effective domains have intersecting relative interiors. The module
also relates infinite values of a function to bounds on its concave conjugate.
-/

@[expose] public section

namespace ERealConvex

/-- Supremum convolution over all decompositions of the argument, with positive infinity
absorbing in the sum. -/
noncomputable def supConvolution {X : Type*} [Sub X] (g h : X → EReal) (x : X) : EReal :=
  ⨆ y, EReal.concaveAdd (g (x - y)) (h y)

/-- A positive-infinite primal value forces the concave conjugate to be negative infinity
at every dual vector. -/
theorem concaveConjugate_eq_bot_of_neg_value_eq_bot
    {m : ℕ} (g : (Fin m → ℝ) → EReal) (u₀ : Fin m → ℝ)
    (hbot : -g u₀ = (⊥ : EReal)) (uStar : Fin m → ℝ) :
    concaveConjugate g uStar = (⊥ : EReal) := by
  rw [concaveConjugate_eq_neg_fenchelConjugate, conjugate_eq_top_of_eq_bot (g := fun u => -g u) hbot]
  simp

/-- One primal value above negative infinity suffices for the concave conjugate to
avoid positive infinity everywhere. -/
theorem concaveConjugate_ne_top_of_value_ne_bot
    {m : ℕ} (g : (Fin m → ℝ) → EReal) (u₀ : Fin m → ℝ)
    (hne : g u₀ ≠ (⊥ : EReal)) (uStar : Fin m → ℝ) :
    concaveConjugate g uStar ≠ (⊤ : EReal) := by
  rw [concaveConjugate_eq_neg_fenchelConjugate]
  exact fun h => fenchelConjugate_ne_bot_of_exists_ne_top m (fun u => -g u)
    ⟨u₀, fun h => hne (EReal.neg_eq_top_iff.mp h)⟩ (-uStar) (EReal.neg_eq_top_iff.mp h)

/-- For two functions with proper convex negatives and intersecting intrinsic relative
interiors of their effective domains, the concave conjugate of the sum is the
supremum convolution of the two concave conjugates. -/
theorem concaveConjugate_add_eq_supConvolution
    {m : ℕ} (g₁ g₂ : (Fin m → ℝ) → EReal)
    (hf₁ : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun u => -g₁ u))
    (hf₂ : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) (fun u => -g₂ u))
    (hri :
      (intrinsicInterior ℝ
          (effectiveDomain (Set.univ : Set (Fin m → ℝ)) (fun u => -g₁ u)) ∩
        intrinsicInterior ℝ
          (effectiveDomain (Set.univ : Set (Fin m → ℝ)) (fun u => -g₂ u))).Nonempty)
    (uStar : Fin m → ℝ) :
    concaveConjugate (fun u => g₁ u + g₂ u) uStar =
      supConvolution (concaveConjugate g₁) (concaveConjugate g₂) uStar := by
  let e := EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)
  have transfer (s : Set (Fin m → ℝ)) {u : Fin m → ℝ}
      (hu : u ∈ intrinsicInterior ℝ s) :
      e.symm u ∈ euclideanRelativeInterior m ((fun x : EuclideanSpace ℝ (Fin m) => (x : Fin m → ℝ)) ⁻¹' s) := by
    have hu' : u ∈ euclideanRelativeInterior_fin m s := by
      rwa [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    obtain ⟨z, hz, rfl⟩ := hu'
    have he : (fun x : EuclideanSpace ℝ (Fin m) => (x : Fin m → ℝ)) ⁻¹' s = e.symm '' s := by
      ext t
      exact ⟨fun ht => ⟨e t, ht, by simp⟩, by rintro ⟨x, hx, rfl⟩; simpa [e] using hx⟩
    rw [he]
    simpa [e] using hz
  have hFen :=
    (conjugate_add_eq_infConv_of_common_ri (fun u => -g₁ u) (fun u => -g₂ u)
      hf₁ hf₂ (by
        obtain ⟨u, hu₁, hu₂⟩ := hri
        exact ⟨e.symm u, transfer _ hu₁, transfer _ hu₂⟩)).1
  have hneg :
      (fun u => -(g₁ u + g₂ u)) = (fun u => -g₁ u + -g₂ u) := by
    funext u
    have h₁ : g₁ u ≠ ⊤ := fun h => hf₁.2.2 u (Set.mem_univ _) (by simp [h])
    have h₂ : g₂ u ≠ ⊤ := fun h => hf₂.2.2 u (Set.mem_univ _) (by simp [h])
    exact EReal.neg_add (Or.inr h₂) (Or.inl h₁)
  rw [concaveConjugate_eq_neg_fenchelConjugate, hneg, hFen]
  have hparam :
      infimal_convolution (fenchelConjugate (fun u => -g₁ u))
          (fenchelConjugate (fun u => -g₂ u)) (-uStar) =
        sInf {r : EReal | ∃ z : Fin m → ℝ, r = fenchelConjugate (fun u => -g₂ u) z +
          fenchelConjugate (fun u => -g₁ u) (-uStar - z)} :=
    infimal_convolution_eq_sInf_param
      (fenchelConjugate (fun u => -g₁ u)) (fenchelConjugate (fun u => -g₂ u)) (-uStar)
  rw [hparam]
  rw [show {r : EReal | ∃ z : Fin m → ℝ, r =
      fenchelConjugate (fun u => -g₂ u) z +
        fenchelConjugate (fun u => -g₁ u) (-uStar - z)} =
        Set.range (fun z : Fin m → ℝ => fenchelConjugate (fun u => -g₂ u) z +
          fenchelConjugate (fun u => -g₁ u) (-uStar - z)) by
    ext r
    exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩]
  rw [sInf_range, ← ereal_iSup_neg_eq_neg_iInf]
  change (⨆ z : Fin m → ℝ, -(fenchelConjugate (fun u => -g₂ u) z +
      fenchelConjugate (fun u => -g₁ u) (-uStar - z))) = _
  rw [← iSup_comp_neg (g := fun z : Fin m → ℝ => -(fenchelConjugate (fun u => -g₂ u) z +
      fenchelConjugate (fun u => -g₁ u) (-uStar - z)))]
  unfold supConvolution
  refine iSup_congr fun v => ?_
  rw [concaveConjugate_eq_neg_fenchelConjugate, concaveConjugate_eq_neg_fenchelConjugate]
  simp [sub_eq_add_neg, add_comm]

end ERealConvex
