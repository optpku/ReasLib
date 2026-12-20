/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.Pointwise
import ReasLib.Analysis.InnerProductSpace.ClosedSum
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Failure of weak separation for closed affine subspaces

Every infinite-dimensional real Hilbert space contains two disjoint
closed affine subspaces that admit no weak separation. The construction
uses closed linear subspaces whose sum is nonclosed, a point in the
closure outside the sum, and the orthogonal complement of that closure.
-/

open scoped Pointwise InnerProductSpace

universe u

namespace AffineSubspace

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- Membership in `C ⊔ Sᗮ` is equivalent to the orthogonal projection onto
`S = (C ⊔ D).topologicalClosure` lying in `C`. -/
private lemma mem_sup_orthogonal_closure_iff
    (C D : Submodule ℝ 𝓗) (x : 𝓗) :
    let S : Submodule ℝ 𝓗 := (C ⊔ D).topologicalClosure
    x ∈ (C ⊔ Sᗮ : Submodule ℝ 𝓗) ↔ S.starProjection x ∈ C := by
  -- The decomposition `x = proj_S x + (x - proj_S x)` separates the `S` and `Sᗮ` directions.
  dsimp
  have hC_le : C ≤ (C ⊔ D).topologicalClosure :=
    le_trans le_sup_left (Submodule.le_topologicalClosure _)
  constructor
  · intro hx
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨c, hc, w, hw, rfl⟩
    have hproj : ((C ⊔ D).topologicalClosure).starProjection (c + w) = c := by
      exact ((C ⊔ D).topologicalClosure).eq_starProjection_of_mem_orthogonal'
        (hC_le hc) hw rfl
    rwa [hproj]
  · intro hx
    rw [Submodule.mem_sup]
    refine ⟨((C ⊔ D).topologicalClosure).starProjection x, hx,
      x - ((C ⊔ D).topologicalClosure).starProjection x,
      ((C ⊔ D).topologicalClosure).sub_starProjection_mem_orthogonal x, by abel_nf⟩

/-- A real linear function `t ↦ t * a` bounded above on the whole real line has zero slope. -/
private lemma eq_zero_of_forall_mul_le {a c : ℝ}
    (hbound : ∀ t : ℝ, t * a ≤ c) : a = 0 := by
  by_contra ha
  have h := hbound ((c + 1) / a)
  rw [div_mul_cancel₀ _ ha] at h
  linarith

/-- An infinite-dimensional real Hilbert space contains disjoint closed affine subspaces
that are not weakly separated. -/
public theorem exists_disjoint_closed_not_separated
    (hinfdim : ¬ FiniteDimensional ℝ 𝓗) :
    ∃ U V : AffineSubspace ℝ 𝓗,
      IsClosed (U : Set 𝓗) ∧ IsClosed (V : Set 𝓗) ∧
      Disjoint (U : Set 𝓗) (V : Set 𝓗) ∧ ¬ AreSeparated (U : Set 𝓗) (V : Set 𝓗) := by
  obtain ⟨C, D, hC_closed, hD_closed, _hCD_disjoint, hCD_nonclosed⟩ :=
    Submodule.exists_disjoint_closed_not_isClosed_sup hinfdim
  let S : Submodule ℝ 𝓗 := (C ⊔ D).topologicalClosure
  have hD_le_S : D ≤ S := le_trans le_sup_right (Submodule.le_topologicalClosure _)
  obtain ⟨z, hzS, hz_not_mem⟩ : ∃ z : 𝓗, z ∈ S ∧ z ∉ C ⊔ D := by
    -- If every point of the closure belonged to `C ⊔ D`, that sum would already be closed.
    by_contra hz_fail
    have hS_le : S ≤ C ⊔ D := by
      intro x hx
      by_contra hx_not
      exact hz_fail ⟨x, hx, hx_not⟩
    have hS_eq : S = C ⊔ D := le_antisymm hS_le (Submodule.le_topologicalClosure _)
    have hclosed : IsClosed (S : Set 𝓗) := Submodule.isClosed_topologicalClosure _
    rw [hS_eq] at hclosed
    exact hCD_nonclosed hclosed
  let U : AffineSubspace ℝ 𝓗 := (C ⊔ Sᗮ).toAffineSubspace
  let V : AffineSubspace ℝ 𝓗 := z +ᵥ D.toAffineSubspace
  refine ⟨U, V, ?_, ?_, ?_, ?_⟩
  · -- The left affine subspace is the preimage of the closed set `C` under the continuous
    -- projection onto `S`.
    have hpreimage : ((C ⊔ Sᗮ : Submodule ℝ 𝓗) : Set 𝓗) =
        S.starProjection ⁻¹' (C : Set 𝓗) :=
      Set.ext (mem_sup_orthogonal_closure_iff C D)
    change IsClosed ((C ⊔ Sᗮ : Submodule ℝ 𝓗) : Set 𝓗)
    rw [hpreimage]
    exact hC_closed.preimage S.starProjection.continuous
  · -- The right affine subspace is a translate of the closed linear subspace `D`.
    change IsClosed (z +ᵥ (D : Set 𝓗))
    simpa [vadd_eq_add] using hD_closed.left_addCoset z
  · -- Any common point would place `z` back in `C ⊔ D`, contradicting the choice of `z`.
    rw [Set.disjoint_left]
    intro x hxU hxV
    change x ∈ (C ⊔ Sᗮ : Submodule ℝ 𝓗) at hxU
    change x ∈ z +ᵥ (D : Set 𝓗) at hxV
    obtain ⟨d, hd, rfl⟩ : ∃ d ∈ D, z + d = x := hxV
    have hxS : z + d ∈ S := S.add_mem hzS (hD_le_S hd)
    have hxC : z + d ∈ C := by
      have hprojC : S.starProjection (z + d) ∈ C :=
        (mem_sup_orthogonal_closure_iff C D (z + d)).1 hxU
      rwa [S.starProjection_eq_self_iff.mpr hxS] at hprojC
    have hz_mem : z ∈ C ⊔ D := by
      rw [Submodule.mem_sup]
      refine ⟨z + d, hxC, -d, D.neg_mem hd, by abel_nf⟩
    exact hz_not_mem hz_mem
  · intro hsep
    obtain ⟨u, hu_ne, hu_sep⟩ :=
      (areSeparated_iff_exists_nonzero_forall_inner_le (U : Set 𝓗) (V : Set 𝓗)).mp hsep
    have hzV : z ∈ (V : Set 𝓗) := by
      change z ∈ z +ᵥ (D : Set 𝓗)
      exact ⟨0, D.zero_mem, by simp [vadd_eq_add]⟩
    have hzero_on_orthogonal : ∀ w ∈ Sᗮ, ⟪w, u⟫_ℝ = 0 := by
      -- Bounding the separator on the full line through an orthogonal direction forces that
      -- direction to be annihilated.
      intro w hw
      apply eq_zero_of_forall_mul_le
      intro t
      have hw_mem : w ∈ (C ⊔ Sᗮ : Submodule ℝ 𝓗) := Submodule.mem_sup_right hw
      have ht_mem : t • w ∈ (C ⊔ Sᗮ : Submodule ℝ 𝓗) := (C ⊔ Sᗮ).smul_mem t hw_mem
      have htU : t • w ∈ (U : Set 𝓗) := ht_mem
      simpa only [real_inner_smul_left] using hu_sep (t • w) htU z hzV
    have hsubset_nonpos :
        ((C ⊔ D : Submodule ℝ 𝓗) : Set 𝓗) ⊆ {s : 𝓗 | ⟪s - z, u⟫_ℝ ≤ 0} := by
      -- Evaluating the separator on `c ∈ C ⊆ U` and `z - d ∈ V` yields the key inequality on
      -- every point `c + d` of the algebraic sum.
      intro s hs
      change s ∈ (C ⊔ D : Submodule ℝ 𝓗) at hs
      rw [Submodule.mem_sup] at hs
      rcases hs with ⟨c, hc, d, hd, rfl⟩
      have hzdV : z - d ∈ (V : Set 𝓗) := by
        change z - d ∈ z +ᵥ (D : Set 𝓗)
        exact ⟨-d, D.neg_mem hd, by simp [vadd_eq_add, sub_eq_add_neg]⟩
      have hcU : c ∈ (U : Set 𝓗) := Submodule.mem_sup_left hc
      have hcd_le := hu_sep c hcU (z - d) hzdV
      have hcalc : ⟪c + d - z, u⟫_ℝ = ⟪c, u⟫_ℝ - ⟪z - d, u⟫_ℝ := by
        calc
          ⟪c + d - z, u⟫_ℝ = ⟪c - (z - d), u⟫_ℝ := by
            congr 1
            abel_nf
          _ = ⟪c, u⟫_ℝ - ⟪z - d, u⟫_ℝ := by
            rw [inner_sub_left]
      change ⟪c + d - z, u⟫_ℝ ≤ 0
      rw [hcalc]
      exact sub_nonpos.mpr hcd_le
    have hclosed_nonpos : IsClosed {s : 𝓗 | ⟪s - z, u⟫_ℝ ≤ 0} := by
      exact isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
    have hnonpos_on_S : ∀ s ∈ S, ⟪s - z, u⟫_ℝ ≤ 0 := by
      -- Closedness propagates the inequality from the dense algebraic sum to the whole closure `S`.
      intro s hs
      have hclosure_subset :
          closure (((C ⊔ D : Submodule ℝ 𝓗) : Set 𝓗)) ⊆ {s : 𝓗 | ⟪s - z, u⟫_ℝ ≤ 0} :=
        closure_minimal hsubset_nonpos hclosed_nonpos
      change s ∈ closure ((C ⊔ D : Submodule ℝ 𝓗) : Set 𝓗) at hs
      exact hclosure_subset hs
    have hzero_on_S_shift : ∀ s ∈ S, ⟪s - z, u⟫_ℝ = 0 := by
      -- Apply the same nonpositivity estimate to the reflected point `2z - s ∈ S` to obtain the
      -- opposite inequality and hence equality.
      intro s hs
      have hs_nonpos : ⟪s - z, u⟫_ℝ ≤ 0 := hnonpos_on_S s hs
      have hsym_mem : (2 : ℝ) • z - s ∈ S := S.sub_mem (S.smul_mem 2 hzS) hs
      have hsym_nonpos := hnonpos_on_S ((2 : ℝ) • z - s) hsym_mem
      have hcalc : ⟪((2 : ℝ) • z - s) - z, u⟫_ℝ = -⟪s - z, u⟫_ℝ := by
        calc
          ⟪((2 : ℝ) • z - s) - z, u⟫_ℝ = ⟪z - s, u⟫_ℝ := by
            rw [two_smul]
            congr 1
            abel
          _ = -⟪s - z, u⟫_ℝ := by
            rw [show z - s = -(s - z) by abel_nf, inner_neg_left]
      have hs_nonneg : 0 ≤ ⟪s - z, u⟫_ℝ := by
        rw [hcalc] at hsym_nonpos
        linarith
      linarith
    have hz_inner_zero : ⟪z, u⟫_ℝ = 0 := by
      have h0 := hzero_on_S_shift 0 S.zero_mem
      simpa using h0
    have hu_mem_orth : u ∈ Sᗮ := by
      -- Vanishing on all of `S` means the separator lies in `Sᗮ`.
      rw [Submodule.mem_orthogonal']
      intro s hs
      have hs_zero : ⟪s - z, u⟫_ℝ = 0 := hzero_on_S_shift s hs
      have hs_right : ⟪s, u⟫_ℝ = 0 := by
        rw [inner_sub_left] at hs_zero
        linarith
      simpa [real_inner_comm] using hs_right
    have hu_mem_orthorth : u ∈ Sᗮᗮ := by
      -- The orthogonal directions are also annihilated, so `u` lies in the double orthogonal.
      rw [Submodule.mem_orthogonal']
      intro w hw
      have hw_zero : ⟪w, u⟫_ℝ = 0 := hzero_on_orthogonal w hw
      simpa [real_inner_comm] using hw_zero
    have hu_mem_S : u ∈ S := by
      rwa [S.orthogonal_orthogonal] at hu_mem_orthorth
    have hu_mem_bot : u ∈ (⊥ : Submodule ℝ 𝓗) := by
      have : u ∈ S ⊓ Sᗮ := ⟨hu_mem_S, hu_mem_orth⟩
      rwa [S.inf_orthogonal_eq_bot] at this
    exact hu_ne ((Submodule.mem_bot ℝ).mp hu_mem_bot)

end AffineSubspace
