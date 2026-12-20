/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.FunctionalAnalysis.SequenceSpace.LInf.Convergent
public import ReasLib.FunctionalAnalysis.SequenceSpace.LInf.Pairing
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A limit functional in the dual of `ℓ∞`

Hahn–Banach extends the ordinary limit on convergent real sequences to a
continuous linear functional on all bounded real sequences. If the extension
were given by pairing with an `ℓ¹` sequence, testing it on the single-coordinate
vectors would force every coefficient to vanish. Its value on the constant
sequence `1` is `1`, so the canonical map from `ℓ¹` to the dual of `ℓ∞` is
not surjective.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 7.
-/

public section

open Filter
open scoped ENNReal lp Topology

namespace lp

/-- Each standard basis vector in `ℓ^∞(ℕ, ℝ)` converges pointwise to `0`. -/
private theorem standardBasisSequence_tendsto_zero
    (n : ℕ) :
    Tendsto (fun m ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)) m) atTop (𝓝 0) := by
  have h_eventually :
      (fun m ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)) m) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    have hmn : m ≠ n := by
      exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self n) hm)
    simp [lp.single_apply, hmn]
  -- Beyond the index `n`, the standard basis vector is identically zero.
  exact (tendsto_congr' h_eventually).2 tendsto_const_nhds

-- Proof sketch: extend the limit functional on the subspace of convergent bounded sequences to all
-- of `ℓ^∞(ℕ, ℝ)` by Hahn--Banach, then test the extension on standard bounded sequences to show that
-- no coefficient sequence in `ℓ¹` can represent it by coordinatewise summation.
/-- There exists a continuous linear functional on `ℓ^∞(ℕ, ℝ)` which agrees with the
ordinary limit on every convergent bounded sequence but does not lie in the range of the canonical
pairing map `ℓ¹(ℕ) → (ℓ^∞(ℕ, ℝ))'`. Equivalently, it is not given by pairing with any `ℓ¹`
sequence. -/
theorem exists_limit_extension_not_mem_range_l1ToLInfDual :
    ∃ F : StrongDual ℝ (ℓ^∞(ℕ, ℝ)),
      (∀ ⦃x : ℓ^∞(ℕ, ℝ)⦄ ⦃l : ℝ⦄, Tendsto (fun n ↦ x n) atTop (𝓝 l) → F x = l) ∧
      F ∉ Set.range l1ToLInfDual := by
  obtain ⟨F, hF_extends, _⟩ :=
    exists_extension_norm_eq convergentSubmodule convergentLimitCLM
  have hF_limit :
      ∀ ⦃x : ℓ^∞(ℕ, ℝ)⦄ ⦃l : ℝ⦄, Tendsto (fun n ↦ x n) atTop (𝓝 l) → F x = l := by
    intro x l hx
    have hx_mem : x ∈ convergentSubmodule := mem_convergentSubmodule.mpr ⟨l, hx⟩
    let xConv : convergentSubmodule := ⟨x, hx_mem⟩
    -- The extension agrees with the limit functional on the convergent subspace.
    exact (hF_extends xConv).trans (convergentLimitCLM_apply_of_tendsto xConv hx)
  refine ⟨F, hF_limit, ?_⟩
  · rintro ⟨b, rfl⟩
    have hb_zero : ∀ n : ℕ, b n = 0 := by
      intro n
      have h_basis :
          l1ToLInfDual b
              (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)) = 0 :=
        hF_limit (standardBasisSequence_tendsto_zero n)
      -- Applying the extension property to the `n`th basis vector kills the `n`th coefficient.
      simpa [l1ToLInfDual_apply_single] using h_basis
    have hb : b = 0 := by
      ext n
      exact hb_zero n
    have h_const :
        l1ToLInfDual b (1 : ℓ^∞(ℕ, ℝ)) = 1 :=
      hF_limit (by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))
    have h_zero :
        l1ToLInfDual b (1 : ℓ^∞(ℕ, ℝ)) = 0 := by
      -- Once all coefficients vanish, the representing functional is the zero functional.
      rw [hb]
      simp
    have : (1 : ℝ) = 0 := h_const.symm.trans h_zero
    exact one_ne_zero this

end lp
