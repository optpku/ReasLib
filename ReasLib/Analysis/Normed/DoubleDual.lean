/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Surjectivity of the canonical bidual maps

The canonical evaluation map into the continuous bidual is surjective exactly when its
weak-to-weak-star version is surjective.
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

end NormedSpace
