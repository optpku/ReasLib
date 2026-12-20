/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.FenchelPairing

/-!
# Common-domain extrema for the Fenchel pairing

For extended-real functions on a finite-dimensional real coordinate space, the primal
supremum of the concave conjugate of `g` minus `f` can be restricted to the
intersection of the effective domain of `f` and the concave domain of that conjugate.
If `f` never takes negative infinity, the discarded terms are all negative infinity.
Dually, the infimum of the convex conjugate of `f` minus `g` can be restricted to
the intersection of the concave domain of `g` and the effective domain of that
conjugate. If `g` never takes positive infinity, the discarded terms are all
positive infinity.

Under these two hypotheses, whenever `fenchelPairing f g` returns a value, that
value equals both restricted extrema.
-/

public section

namespace ERealConvex

/-- The primal supremum can be restricted to the common domain if the convex input never takes negative infinity. -/
theorem fenchelPairing_iSup_restrict {n : Nat}
    {f g : (Fin n → ℝ) → EReal}
    (hf : ∀ x, f x ≠ ⊥) :
    (⨆ x : {x : (Fin n → ℝ) // x ∈ effective_domain f},
      concaveConjugateOnDomain g x.1 - f x.1) =
      (⨆ x :
          {x : (Fin n → ℝ) //
            x ∈ effective_domain f ∧ x ∈ concaveDomain (concaveConjugateOnDomain g)},
        concaveConjugateOnDomain g x.1 - f x.1) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_
    intro x
    by_cases hxStar : x.1 ∈ concaveDomain (concaveConjugateOnDomain g)
    · exact le_iSup_of_le ⟨x.1, ⟨x.2, hxStar⟩⟩ le_rfl
    · have hbot : concaveConjugateOnDomain g x.1 = (⊥ : EReal) := by
        simpa [concaveDomain, bot_lt_iff_ne_bot] using hxStar
      have hfx_ne_bot : f x.1 ≠ (⊥ : EReal) := hf x.1
      have hterm : concaveConjugateOnDomain g x.1 - f x.1 = (⊥ : EReal) := by
        simpa [hbot] using (EReal.bot_sub hfx_ne_bot)
      rw [hterm]
      exact bot_le
  · refine iSup_le ?_
    intro x
    exact le_iSup_of_le ⟨x.1, x.2.1⟩ le_rfl

/-- The dual infimum can be restricted to the common domain if the concave input never takes positive infinity. -/
theorem fenchelPairing_iInf_restrict {n : Nat}
    {f g : (Fin n → ℝ) → EReal}
    (hg : ∀ y, -g y ≠ ⊥) :
    (⨅ y : {y : (Fin n → ℝ) // y ∈ concaveDomain g},
      convexConjugateOnDomain f y.1 - g y.1) =
      (⨅ y :
          {y : (Fin n → ℝ) //
            y ∈ concaveDomain g ∧ y ∈ effective_domain (convexConjugateOnDomain f)},
        convexConjugateOnDomain f y.1 - g y.1) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf ?_
    intro y
    exact iInf_le (fun z : {z : Fin n → ℝ // z ∈ concaveDomain g} =>
      convexConjugateOnDomain f z.1 - g z.1) ⟨y.1, y.2.1⟩
  · refine le_iInf ?_
    intro y
    by_cases hyStar : y.1 ∈ effective_domain (convexConjugateOnDomain f)
    · exact iInf_le
        (fun z :
          {z : (Fin n → ℝ) //
            z ∈ concaveDomain g ∧ z ∈ effective_domain (convexConjugateOnDomain f)} =>
          convexConjugateOnDomain f z.1 - g z.1) ⟨y.1, ⟨y.2, hyStar⟩⟩
    · have htop : convexConjugateOnDomain f y.1 = (⊤ : EReal) := by
        have hnotlt : ¬ convexConjugateOnDomain f y.1 < (⊤ : EReal) := by
          simpa [effective_domain] using hyStar
        exact (top_le_iff).1 ((not_lt).1 hnotlt)
      have hgy_ne_top : g y.1 ≠ (⊤ : EReal) := by
        intro hgy_top
        have hneg_ne_bot : -g y.1 ≠ (⊥ : EReal) := hg y.1
        exact hneg_ne_bot (by simpa [hgy_top])
      have hterm : convexConjugateOnDomain f y.1 - g y.1 = (⊤ : EReal) := by
        simpa [htop] using (EReal.top_sub hgy_ne_top)
      rw [hterm]
      exact le_top

/-- A defined Fenchel pairing equals both common-domain extrema when the convex input
never takes negative infinity and the concave input never takes positive infinity. -/
theorem fenchelPairing_eq_extrema {n : Nat}
    {f g : (Fin n → ℝ) → EReal}
    (hf : ∀ x, f x ≠ ⊥)
    (hg : ∀ y, -g y ≠ ⊥) :
    ∀ {c : EReal},
      fenchelPairing f g = some c →
        c =
            (⨆ x :
                {x : (Fin n → ℝ) //
                  x ∈ effective_domain f ∧ x ∈ concaveDomain (concaveConjugateOnDomain g)},
              concaveConjugateOnDomain g x.1 - f x.1) ∧
          c =
            (⨅ y :
                {y : (Fin n → ℝ) //
                  y ∈ concaveDomain g ∧ y ∈ effective_domain (convexConjugateOnDomain f)},
              convexConjugateOnDomain f y.1 - g y.1) := by
  intro c hc
  unfold fenchelPairing at hc
  dsimp at hc
  split_ifs at hc with hEq
  injection hc with hcEq
  subst hcEq
  constructor
  · trans (⨆ x : {x : (Fin n → ℝ) // x ∈ effective_domain f},
      concaveConjugateOnDomain g x.1 - f x.1)
    · rfl
    · exact fenchelPairing_iSup_restrict hf
  · trans (⨅ y : {y : (Fin n → ℝ) // y ∈ concaveDomain g},
      convexConjugateOnDomain f y.1 - g y.1)
    · exact hEq
    · exact fenchelPairing_iInf_restrict hg

end ERealConvex
