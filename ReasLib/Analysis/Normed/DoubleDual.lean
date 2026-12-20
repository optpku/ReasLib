/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Surjectivity of the canonical bidual maps

The canonical evaluation map into the continuous bidual is surjective exactly when its
weak-to-weak-star version is surjective.
Surjective transposed dual pairings give a criterion for this surjectivity over the reals.
-/

public section

namespace NormedSpace

/-- For a seminormed space over a nontrivially normed field, the canonical weak-to-weak-star
bidual map is surjective if and only if the canonical continuous bidual map is surjective. -/
theorem surjective_inclusionInDoubleDualWeak_iff
    (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Function.Surjective (inclusionInDoubleDualWeak 𝕜 E) ↔
      Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  constructor
  · intro h Φ
    obtain ⟨x, hx⟩ := h (StrongDual.toWeakDual Φ)
    refine ⟨(toWeakSpace 𝕜 E).symm x, ?_⟩
    apply StrongDual.toWeakDual.injective
    exact hx
  · intro h Φ
    obtain ⟨x, hx⟩ := h (WeakDual.toStrongDual Φ)
    refine ⟨toWeakSpace 𝕜 E x, ?_⟩
    apply WeakDual.toStrongDual.injective
    exact hx

/-- If two surjective continuous linear maps from real normed spaces into each other's
strong duals have transposed evaluations, the canonical bidual inclusion of the first space
is surjective. -/
lemma inclusionInDoubleDual_surjective_of_dualPair
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] StrongDual ℝ F) (Q : F →L[ℝ] StrongDual ℝ E)
    (hflip : ∀ x y, P x y = Q y x)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  obtain ⟨x, hx⟩ := hP (Φ.comp Q)
  refine ⟨x, ?_⟩
  ext g
  obtain ⟨y, rfl⟩ := hQ g
  change Q y x = Φ (Q y)
  rw [← hflip, hx]
  rfl

/-- Two surjective continuous linear maps from real normed spaces into each other's
strong duals, with transposed evaluations, fill the weak-star bidual of the first space.
The canonical weak-to-weak-star bidual map therefore has closed range. -/
lemma isClosed_range_inclusionInDoubleDualWeak_of_dualPair
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] StrongDual ℝ F) (Q : F →L[ℝ] StrongDual ℝ E)
    (hflip : ∀ x y, P x y = Q y x)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q) :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ E)) := by
  have hsurj := (surjective_inclusionInDoubleDualWeak_iff ℝ E).mpr
    (inclusionInDoubleDual_surjective_of_dualPair P Q hflip hP hQ)
  rw [Set.range_eq_univ.mpr hsurj]
  exact isClosed_univ

end NormedSpace
