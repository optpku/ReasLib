/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting homotopies of paths

Two paths in the base of a covering map that are homotopic relative to their
endpoints have lifts homotopic relative to their endpoints, provided both
lifts start at the same point. In particular, the lifted terminal point
depends only on the endpoint-fixed homotopy class and the chosen initial
lift.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 2.
-/

open scoped unitInterval

universe u v

public section

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

namespace IsCoveringMap

variable {p : E → B}

/-- Homotopic paths in the base of a covering map lift to paths homotopic relative to their endpoints when they start at the same point over the common source. -/
theorem liftPath_homotopicRel_of_homotopic (hp : IsCoveringMap p) {b₀ b₁ : B}
    {γ₀ γ₁ : Path b₀ b₁} (h : γ₀.Homotopic γ₁) (e : E) (he : p e = b₀) :
    (hp.liftPath γ₀ e (γ₀.source.trans he.symm)).HomotopicRel
      (hp.liftPath γ₁ e (γ₁.source.trans he.symm)) {0, 1} := by
  obtain ⟨H⟩ := h
  refine (hp.homotopicRel_iff_comp ?_).2 ?_
  · exact ⟨0, by simp, by simp [hp.liftPath_zero]⟩
  · convert (show (γ₀ : C(I, B)).HomotopicRel γ₁ {0, 1} from ⟨H⟩) using 1
    · ext t
      exact congr_fun (hp.liftPath_lifts γ₀ e (γ₀.source.trans he.symm)) t
    · ext t
      exact congr_fun (hp.liftPath_lifts γ₁ e (γ₁.source.trans he.symm)) t

/-- Homotopic base paths with a common starting lift have equal lifted endpoints. -/
theorem liftPath_apply_one_eq_of_homotopic (hp : IsCoveringMap p) {b₀ b₁ : B}
    {γ₀ γ₁ : Path b₀ b₁} (h : γ₀.Homotopic γ₁) (e : E) (he : p e = b₀) :
    hp.liftPath γ₀ e (γ₀.source.trans he.symm) 1 =
      hp.liftPath γ₁ e (γ₁.source.trans he.symm) 1 := by
  obtain ⟨H⟩ := h
  exact hp.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ e
    (γ₀.source.trans he.symm) (γ₁.source.trans he.symm)

end IsCoveringMap
