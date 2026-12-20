/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Primal
public import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real epigraphs of Fenchel conjugates and biconjugates

A pair `(u, μ)` lies in the real-height epigraph of the primal conjugate
exactly when the affine function `x ↦ ⟪x, u⟫ - μ` minorizes the original
function. If the conjugate has nonempty effective domain, separation by
these minorants shows that the biconjugate's real-height epigraph is the
closed convex hull of the original real-height epigraph.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ERealFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A conjugate has value at most a real height exactly when the corresponding continuous
affine function minorizes the original function. -/
theorem mem_realEpigraph_primalConjugate_iff (f : H → EReal) (u : H) (μ : ℝ) :
    (u, μ) ∈ realEpigraph (conjugate_function_primal f) ↔
      ∀ x : H, ((⟪x, u⟫_ℝ - μ : ℝ) : EReal) ≤ f x := by
  rw [mem_realEpigraph, primalConjugate_eq_iSup, iSup_le_iff]
  simp only [InnerProductSpace.toDualMap_apply_apply]
  apply forall_congr'
  intro x
  rw [EReal.coe_sub,
    EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top μ)) (.inr (EReal.coe_ne_bot μ)),
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot μ)) (.inl (EReal.coe_ne_top μ)),
    add_comm (f x)]

/-- Every real-height point of the epigraph belongs to the epigraph of the biconjugate. -/
theorem epigraph_subset_biconjugate (f : H → EReal) :
    realEpigraph f ⊆ realEpigraph (conjugate_function_primal (conjugate_function_primal f)) := by
  rintro ⟨x, t⟩ hx
  apply (mem_realEpigraph_primalConjugate_iff _ _ _).mpr
  intro u
  rw [EReal.coe_sub, primalConjugate_eq_iSup, real_inner_comm x u]
  apply (EReal.sub_le_sub le_rfl (mem_realEpigraph.mp hx)).trans
  exact le_iSup (fun z : H ↦ ((⟪z, u⟫_ℝ : ℝ) : EReal) - f z) x

private theorem lower_affine_of_epigraph {f : H → EReal} {u : H} {k : ℝ}
    (h : ∀ z s, (z, s) ∈ realEpigraph f → ⟪z, u⟫_ℝ - k ≤ s) :
    (u, k) ∈ realEpigraph (conjugate_function_primal f) := by
  apply (mem_realEpigraph_primalConjugate_iff _ _ _).mpr
  intro z
  by_contra! hn
  obtain ⟨s, hs, ht⟩ := EReal.lt_iff_exists_real_btwn.mp hn
  exact (not_lt_of_ge (h z s (mem_realEpigraph.mpr hs.le))) (EReal.coe_lt_coe_iff.mp ht)

variable [CompleteSpace H]

/-- A continuous separator of a point below the closed convex hull of an epigraph can be chosen with
strictly negative vertical coefficient when an affine minorant is available. -/
private theorem exists_strict_affine_separator (f : H → EReal)
    {u₀ : H} {k₀ : ℝ} (h₀ : (u₀, k₀) ∈ realEpigraph (conjugate_function_primal f))
    {x : H} {t : ℝ} (hx : (x, t) ∉ closedConvexHull ℝ (realEpigraph f)) :
    ∃ u : H, ∃ k : ℝ, (u, k) ∈ realEpigraph (conjugate_function_primal f) ∧ t < ⟪x, u⟫_ℝ - k := by
  by_cases he : (realEpigraph f).Nonempty
  · obtain ⟨L, c, hsep, hgap⟩ :=
      geometric_hahn_banach_closed_point (convex_closedConvexHull (𝕜 := ℝ) (s := realEpigraph f))
        isClosed_closedConvexHull hx
    let A : H := (InnerProductSpace.toDual ℝ H).symm (L.comp (ContinuousLinearMap.inl ℝ H ℝ))
    let b : ℝ := L (0, 1)
    have hL (z : H) (s : ℝ) : L (z, s) = ⟪z, A⟫_ℝ + b * s := by
      rw [real_inner_comm A z, InnerProductSpace.toDual_symm_apply]
      have hp : (z, s) = (z, (0 : ℝ)) + s • ((0 : H), (1 : ℝ)) := by
        ext <;> simp
      rw [hp, map_add, map_smul]
      simp [b, smul_eq_mul, mul_comm]
    have hbase z s (hs : (z, s) ∈ realEpigraph f) : ⟪z, A⟫_ℝ + b * s < c := by
      rw [← hL]
      exact hsep _ (subset_closedConvexHull hs)
    rw [hL] at hgap
    -- Raising the height at a fixed base point forces the vertical coefficient to be nonpositive.
    have hb : b ≤ 0 := by
      by_contra! hpos
      obtain ⟨⟨z, s⟩, hs⟩ := he
      let r := max s ((c - ⟪z, A⟫_ℝ) / b)
      have hr : (z, r) ∈ realEpigraph f := mem_realEpigraph.mpr
        ((mem_realEpigraph.mp hs).trans (EReal.coe_le_coe (le_max_left _ _)))
      have hc := (div_le_iff₀ hpos).mp (le_max_right s ((c - ⟪z, A⟫_ℝ) / b))
      have hh := hbase z r hr
      dsimp [r] at hh
      linarith [mul_comm b (max s ((c - ⟪z, A⟫_ℝ) / b))]
    -- Add the known affine minorant to a multiple of the separator. This makes the
    -- vertical coefficient strictly negative, even for a horizontal separator.
    obtain ⟨n, hn⟩ := exists_nat_gt ((k₀ + t - ⟪x, u₀⟫_ℝ) / (⟪x, A⟫_ℝ + b * t - c))
    have hn' := (div_lt_iff₀ (by linarith : 0 < ⟪x, A⟫_ℝ + b * t - c)).mp hn
    let D := 1 - (n : ℝ) * b
    have hD : 0 < D :=
      sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hb).trans_lt zero_lt_one)
    let u := D⁻¹ • ((n : ℝ) • A + u₀)
    let k := ((n : ℝ) * c + k₀) / D
    have hcalc (z : H) : ⟪z, u⟫_ℝ - k = ((n : ℝ) * ⟪z, A⟫_ℝ + ⟪z, u₀⟫_ℝ - ((n : ℝ) * c + k₀)) / D := by
      simp only [u, k, inner_smul_right, inner_add_right]
      ring
    refine ⟨u, k, lower_affine_of_epigraph ?_, ?_⟩
    · intro z s hs
      rw [hcalc, div_le_iff₀ hD]
      have hminor := ((mem_realEpigraph_primalConjugate_iff _ _ _).mp h₀ z).trans (mem_realEpigraph.mp hs)
      have hreal := EReal.coe_le_coe_iff.mp hminor
      have hscaled := mul_le_mul_of_nonneg_left (hbase z s hs).le (Nat.cast_nonneg (α := ℝ) n)
      dsimp [D]
      linarith only [hreal, hscaled]
    · rw [hcalc, lt_div_iff₀ hD]
      dsimp [D]
      linarith only [hn']
  · refine ⟨0, -(t + 1), lower_affine_of_epigraph (fun z s hs ↦ (he ⟨(z, s), hs⟩).elim), ?_⟩
    simp

/-- On a real Hilbert space, if the conjugate has nonempty effective domain, the real-height
epigraph of the biconjugate is the closed convex hull of the original epigraph. -/
theorem realEpigraph_biconjugate_eq_closedConvexHull (f : H → EReal)
    (hdom : (effective_domain (conjugate_function_primal f)).Nonempty) :
    realEpigraph (conjugate_function_primal (conjugate_function_primal f)) =
      closedConvexHull ℝ (realEpigraph f) := by
  apply Set.Subset.antisymm _ (closedConvexHull_min (epigraph_subset_biconjugate f)
    (conjugate_function_closed_and_convex _).2
    (conjugate_function_lowerSemicontinuous _).isClosed_real_epigraph)
  rintro ⟨x, t⟩ hp
  by_contra hx
  obtain ⟨u₀, hu₀⟩ := hdom
  have h₀ := EReal.le_coe_toReal (mem_effective_domain_iff_ne_top.mp hu₀)
  obtain ⟨u, k, hk, hgap⟩ := exists_strict_affine_separator f (mem_realEpigraph.mpr h₀) hx
  have h := ((mem_realEpigraph_primalConjugate_iff _ _ _).mp hp u).trans (mem_realEpigraph.mp hk)
  rw [real_inner_comm x u] at h
  linarith [EReal.coe_le_coe_iff.mp h]

end ERealFunction
