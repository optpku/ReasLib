/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction
public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Bifunction.SaddleEquivalence
public import ReasLib.Analysis.Convex.Bifunction.SliceClosure.Negation
public import ReasLib.Analysis.Convex.Jensen.BallExtrema

/-!
# Inversion of saddle bifunctions

The inverse of an extended-real-valued kernel swaps its arguments and negates its
value. Inversion exchanges the first and second saddle domains, preserving
properness. It also interchanges the concave closure in the first variable and the
convex closure in the second variable.

For concave-convex kernels on finite-dimensional real coordinate spaces, inversion
preserves the concave-convex orientation when the kernels avoid positive infinity.
Under the same restriction it preserves saddle equivalence.
-/

@[expose] public section

namespace Bifunction

variable {m n : ℕ}

/-- Swapping and negating a concave-convex kernel preserves its orientation if it
avoids positive infinity. -/
theorem IsConcaveConvexOn.inverse_of_noTop
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : IsConcaveConvexOn Set.univ Set.univ K) (hNoTop : ∀ u v, K u v ≠ ⊤) :
    IsConcaveConvexOn Set.univ Set.univ (bifunctionInverse K) := by
  constructor
  · intro u hu
    exact (hK.2 u hu).neg
  · intro v hv
    exact (hK.1 v hv).neg_of_noTop (fun u _ ↦ hNoTop u v)

/-- The concave first closure of the inverse kernel is the inverse of the original
convex second closure. -/
theorem concaveClosureInFirst_inverse (K : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    concaveClosureInFirst (bifunctionInverse K) =
      bifunctionInverse (convexClosureInSecond K) := by
  have hInv : bifunctionInverse (bifunctionInverse K) = K := by
    funext u v
    simp [bifunctionInverse]
  have h := convexClosureInSecond_swap_neg (K := bifunctionInverse K)
  change ∀ (v : Fin n → ℝ) (u : Fin m → ℝ),
    convexClosureInSecond (bifunctionInverse (bifunctionInverse K)) u v =
    -concaveClosureInFirst (bifunctionInverse K) v u at h
  rw [hInv] at h
  funext v u
  simpa [bifunctionInverse] using (congrArg Neg.neg (h v u)).symm

/-- Inversion preserves saddle equivalence when both kernels avoid positive infinity. -/
theorem saddleEquivalent_inverse_of_noTop
    {K L : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (h : saddleEquivalent K L)
    (hK : ∀ u v, K u v ≠ ⊤) (hL : ∀ u v, L u v ≠ ⊤) :
    saddleEquivalent (bifunctionInverse K) (bifunctionInverse L) := by
  rcases h with ⟨hKo, hLo, hFirst, hSecond⟩
  refine ⟨hKo.inverse_of_noTop hK, hLo.inverse_of_noTop hL, ?_, ?_⟩
  · rw [concaveClosureInFirst_inverse, concaveClosureInFirst_inverse, hSecond]
  · funext v u
    change convexClosureInSecond (fun v' u' ↦ -K u' v') v u =
      convexClosureInSecond (fun v' u' ↦ -L u' v') v u
    rw [convexClosureInSecond_swap_neg, convexClosureInSecond_swap_neg, hFirst]

/-- The first domain of the inverse kernel is the second domain of the original kernel. -/
theorem saddleFirstDomain_inverse {U X : Type*} (K : U → X → EReal) :
    saddleFirstDomain (bifunctionInverse K) = saddleSecondDomain K := by
  ext v
  simp only [mem_saddleFirstDomain, mem_saddleSecondDomain, bifunctionInverse,
    bot_lt_iff_ne_bot, lt_top_iff_ne_top, ne_eq, EReal.neg_eq_bot_iff]

/-- The second domain of the inverse kernel is the first domain of the original kernel. -/
theorem saddleSecondDomain_inverse {U X : Type*} (K : U → X → EReal) :
    saddleSecondDomain (bifunctionInverse K) = saddleFirstDomain K := by
  ext u
  simp only [mem_saddleFirstDomain, mem_saddleSecondDomain, bifunctionInverse,
    bot_lt_iff_ne_bot, lt_top_iff_ne_top, ne_eq, EReal.neg_eq_top_iff]

/-- Swapping the two coordinates of a saddle domain witness proves properness of the inverse. -/
theorem IsProperSaddleFunction.inverse {U X : Type*} {K : U → X → EReal}
    (hK : IsProperSaddleFunction K) : IsProperSaddleFunction (bifunctionInverse K) := by
  obtain ⟨⟨u, v⟩, huv⟩ := Set.nonempty_iff_ne_empty.mpr hK
  apply Set.nonempty_iff_ne_empty.mp
  change (saddleFirstDomain (bifunctionInverse K) ×ˢ saddleSecondDomain (bifunctionInverse K)).Nonempty
  rw [saddleFirstDomain_inverse, saddleSecondDomain_inverse]
  exact ⟨(v, u), (Set.mem_prod.mp huv).2, (Set.mem_prod.mp huv).1⟩

end Bifunction
