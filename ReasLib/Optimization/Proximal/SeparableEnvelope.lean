/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Envelope
public import ReasLib.Data.EReal.Infimum
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.SeparableSum
public import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Data.EReal.BigOperators

/-!
# Moreau envelopes of separable sums

On a finite ℓ² product of normed additive groups, the squared-distance
penalty splits into coordinate penalties. If each coordinate function has
nonempty effective domain, the Moreau envelope of the separable sum at a
point is the sum of the coordinate envelopes at that point's coordinates.
The proof handles a coordinate value of `⊥` directly and otherwise separates
the infimum using finite sums and witnesses with values below `⊤`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

open scoped BigOperators

universe u v

noncomputable section

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]

/-- The Moreau penalized objective of a separable sum on a finite L² product equals the
sum of the coordinate penalized objectives, for any positive parameter. -/
lemma separable_moreau_objective_eq_sum_coordinate_objectives
    (f : ∀ i, E i → EReal) (μ : PosReal) (x u : PiLp (2 : ENNReal) E) :
    PiLp.separableSum f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) =
      ∑ i, (f i (u i) + ((((1 / (2 * μ) : ℝ) * ‖x i - u i‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
  -- Expand both the separable sum and the `L²` product norm into coordinatewise finite sums.
  rw [PiLp.separableSum_apply, PiLp.norm_sq_eq_of_L2]
  simp_rw [PiLp.sub_apply]
  have hquad :
      ((((1 / (2 * μ) : ℝ) * ∑ i, ‖x i - u i‖ ^ (2 : ℕ)) : ℝ) : EReal) =
        ∑ i, ((((1 / (2 * μ) : ℝ) * ‖x i - u i‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
    rw [Finset.mul_sum]
    exact
      (EReal.coe_finsetSum Finset.univ
        (fun i : ι ↦ (1 / (2 * μ) : ℝ) * ‖x i - u i‖ ^ (2 : ℕ)))
  -- After distributing the scalar penalty over the finite sum, each coordinate is independent.
  rw [hquad, ← Finset.sum_add_distrib]

/-- The Moreau envelope of a separable sum on a finite L² product of normed additive
commutative groups is the sum of the coordinate envelopes when each coordinate function
has nonempty effective domain. These domain witnesses have values strictly below top and
may equal bottom; no convexity, closedness, or existence of minimizers is required. -/
theorem moreau_envelope_separableSum_eq_sum
    (f : ∀ i, E i → EReal) (hdom : ∀ i, (effective_domain (f i)).Nonempty)
    (μ : PosReal) (x : PiLp (2 : ENNReal) E) :
    M[μ, PiLp.separableSum f] x = ∑ i, M[μ, f i] (x i) := by
  classical
  by_cases hbot : ∃ i u, f i u = ⊥
  · rcases hbot with ⟨i, u, hu⟩
    choose y hy using hdom
    let z : PiLp (2 : ENNReal) E := WithLp.toLp 2 (Function.update y i u)
    have hsep_bot : PiLp.separableSum f z = ⊥ := by
      -- Put the bad coordinate into the product point; one `⊥` summand forces the whole sum to `⊥`.
      rw [PiLp.separableSum_apply]
      simpa [z, hu] using!
        (WithBot.sum_eq_bot_iff (s := Finset.univ) (f := fun j ↦ f j (z j))).2
          ⟨i, by simp, by simpa [z] using! hu⟩
    have hsep_bot_exists : ∃ z : PiLp (2 : ENNReal) E, PiLp.separableSum f z = ⊥ := ⟨z, hsep_bot⟩
    have hlhs_bot : M[μ, PiLp.separableSum f] x = ⊥ := by
      exact moreau_envelope_eq_bot_of_exists_eq_bot hsep_bot_exists μ x
    have hcoord_bot : M[μ, f i] (x i) = ⊥ := by
      exact moreau_envelope_eq_bot_of_exists_eq_bot ⟨u, hu⟩ μ (x i)
    have hrhs_bot : (∑ j, M[μ, f j] (x j)) = ⊥ := by
      simpa using!
        (WithBot.sum_eq_bot_iff (s := Finset.univ) (f := fun j ↦ M[μ, f j] (x j))).2
          ⟨i, by simp, hcoord_bot⟩
    rw [hlhs_bot, hrhs_bot]
  · have hf_ne_bot : ∀ i u, f i u ≠ ⊥ := by
      intro i u hfu
      exact hbot ⟨i, u, hfu⟩
    let G : ∀ i, E i → EReal := fun i u ↦
      f i u + ((((1 / (2 * μ) : ℝ) * ‖x i - u‖ ^ (2 : ℕ)) : ℝ) : EReal)
    have hG_ne_bot : ∀ i u, G i u ≠ ⊥ := by
      intro i u
      simpa [G, EReal.add_ne_bot_iff] using
        (show f i u ≠ ⊥ ∧ ((((1 / (2 * μ) : ℝ) * ‖x i - u‖ ^ (2 : ℕ)) : ℝ) : EReal) ≠ ⊥ from
          ⟨hf_ne_bot i u, EReal.coe_ne_bot _⟩)
    have hG_dom : ∀ i, ∃ u, G i u < ⊤ := by
      intro i
      rcases hdom i with ⟨u, hu_dom⟩
      refine ⟨u, ?_⟩
      -- The domain witness is below top, and the quadratic term is always finite.
      simpa [G] using!
        EReal.add_lt_top (lt_top_iff_ne_top.mp hu_dom) (EReal.coe_ne_top _)
    let e : ((i : ι) → E i) ≃ PiLp (2 : ENNReal) E :=
      (WithLp.equiv 2 ((i : ι) → E i)).symm
    -- Work directly with infima: domain witnesses need not provide minimizers.
    calc
      M[μ, PiLp.separableSum f] x =
          (⨅ u : PiLp (2 : ENNReal) E, ∑ i, G i (u i)) := by
            rw [moreau_envelope_apply]
            refine iInf_congr fun u ↦ ?_
            simpa [G] using
              separable_moreau_objective_eq_sum_coordinate_objectives f μ x u
      _ = (⨅ v : (i : ι) → E i, ∑ i, G i (v i)) := by
            refine Equiv.iInf_congr e.symm ?_
            intro v
            simp [e]
      _ = ∑ i, ⨅ u, G i u := by
            exact iInf_sum_pi_eq_sum_iInf_of_ne_bot_of_lt_top_witness G hG_ne_bot hG_dom
      _ = ∑ i, M[μ, f i] (x i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [G, moreau_envelope_apply]
