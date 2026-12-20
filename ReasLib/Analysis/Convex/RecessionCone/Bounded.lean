/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Calculus
public import ReasLib.Analysis.Convex.RecessionCone.AffineSubspace
public import ReasLib.Analysis.Convex.RecessionCone.Translation
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.Convex.RecessionCone.BoundedSum
import Mathlib.Analysis.Normed.Affine.AsymptoticCone
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Boundedness and recession directions

A nonempty closed convex set in a finite-dimensional real normed space is
bounded exactly when its recession cone is `{0}`. This criterion is given for
both ray and translation recession cones. For a closed convex set in
Euclidean space, one nonempty bounded affine slice implies boundedness of
every parallel slice.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

/-- An unbounded nonempty closed convex set in a finite-dimensional real normed space
has a nonzero recession direction. -/
theorem exists_nonzero_mem_recessionCone_of_unbounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (hCunbdd : ¬ Bornology.IsBounded C) :
    ∃ y, y ≠ 0 ∧ y ∈ Set.rayRecessionCone ℝ C := by
  rw [recessionCone_eq_asymptoticCone hCne hCclosed hCconv]
  exact not_bounded_iff_exists_ne_zero_mem_asymptoticCone.mp hCunbdd

/-- A nonempty closed convex set in Euclidean space is bounded exactly when its recession
cone consists of the zero vector alone. -/
theorem bounded_iff_recessionCone_eq_singleton_zero {n : Nat}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) :
    Bornology.IsBounded C ↔ Set.rayRecessionCone ℝ C = {0} := by
  refine ⟨fun hb => hb.recessionCone_eq_singleton_zero hCne, ?_⟩
  intro hcone
  by_contra hb
  obtain ⟨y, hy0, hy⟩ := exists_nonzero_mem_recessionCone_of_unbounded hCne hCclosed hCconv hb
  rw [hcone, Set.mem_singleton_iff] at hy
  exact hy0 hy

/-- If a closed convex set has a nonempty bounded slice along an affine subspace,
then the recession cone of any nonempty parallel slice consists of zero alone. -/
theorem boundedness_via_recessionCone_inter {n : Nat} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    {M M' : AffineSubspace Real (EuclideanSpace ℝ (Fin n))}
    (hMCne : ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ C).Nonempty)
    (hMCbdd : Bornology.IsBounded ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ C))
    (hM'Cne : ((M' : Set (EuclideanSpace ℝ (Fin n))) ∩ C).Nonempty)
    (hparallel : M'.direction = M.direction) :
    Set.rayRecessionCone ℝ ((M' : Set (EuclideanSpace ℝ (Fin n))) ∩ C) = {0} := by
  obtain ⟨x, hx⟩ := hMCne
  obtain ⟨x', hx'⟩ := hM'Cne
  have hM : (M : Set _).Nonempty := ⟨x, hx.1⟩
  have hM' : (M' : Set _).Nonempty := ⟨x', hx'.1⟩
  rw [recessionCone_inter_eq (AffineSubspace.closed_of_finiteDimensional (s := M'))
      hCclosed M'.convex hCconv ⟨x', hx'⟩,
    recessionCone_affine_parallel_eq hM hM' hparallel,
    ← recessionCone_inter_eq (AffineSubspace.closed_of_finiteDimensional (s := M))
      hCclosed M.convex hCconv ⟨x, hx⟩]
  exact hMCbdd.recessionCone_eq_singleton_zero ⟨x, hx⟩

/-- If a closed convex set has a nonempty bounded intersection with an affine subspace
`M`, its intersection with every affine subspace parallel to `M` is bounded. -/
theorem bounded_inter_of_parallel_affine {n : Nat} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (M : AffineSubspace Real (EuclideanSpace ℝ (Fin n)))
    (hMCne : ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ C).Nonempty)
    (hMCbdd : Bornology.IsBounded ((M : Set (EuclideanSpace ℝ (Fin n))) ∩ C)) :
    ∀ (M' : AffineSubspace Real (EuclideanSpace ℝ (Fin n))),
      M'.direction = M.direction →
      Bornology.IsBounded ((M' : Set (EuclideanSpace ℝ (Fin n))) ∩ C) := by
  intro M' hparallel
  by_cases hM'Cne : ((M' : Set (EuclideanSpace ℝ (Fin n))) ∩ C).Nonempty
  · have hM'Crec :
        Set.rayRecessionCone ℝ ((M' : Set (EuclideanSpace ℝ (Fin n))) ∩ C) = {0} :=
      boundedness_via_recessionCone_inter (C := C) hCclosed hCconv
        (M := M) (M' := M') hMCne hMCbdd hM'Cne hparallel
    have hM'closed : IsClosed (M' : Set (EuclideanSpace ℝ (Fin n))) := by
      simpa using (AffineSubspace.closed_of_finiteDimensional (s := M'))
    have hM'conv : Convex Real (M' : Set (EuclideanSpace ℝ (Fin n))) := M'.convex
    have hM'Cclosed : IsClosed ((M' : Set (EuclideanSpace ℝ (Fin n))) ∩ C) :=
      hM'closed.inter hCclosed
    have hM'Cconv : Convex Real ((M' : Set (EuclideanSpace ℝ (Fin n))) ∩ C) :=
      hM'conv.inter hCconv
    exact
      (bounded_iff_recessionCone_eq_singleton_zero
          (C := (M' : Set (EuclideanSpace ℝ (Fin n))) ∩ C) hM'Cne hM'Cclosed
          hM'Cconv).2 hM'Crec
  · rw [Set.not_nonempty_iff_eq_empty.mp hM'Cne]
    exact Bornology.isBounded_empty

universe u

namespace Set

open Filter
open scoped Topology Pointwise

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [NormedSpace ℝ 𝓗] [FiniteDimensional ℝ 𝓗]

omit [FiniteDimensional ℝ 𝓗] in
/-- Every translation recession direction of a nonempty bounded convex set is zero. -/
private lemma eq_zero_of_mem_recessionCone_of_bounded {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_bounded : Bornology.IsBounded C) (hC_convex : Convex ℝ C)
    {x : 𝓗} (hx : x ∈ translationRecessionCone C) : x = 0 := by
  rcases hC_nonempty with ⟨y, hy⟩
  rcases isBounded_iff_forall_norm_le.mp hC_bounded with ⟨R, hR⟩
  by_contra hx_ne
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + ‖y‖) / ‖x‖)
  have hn' : (R + ‖y‖) / ‖x‖ < (n : ℝ) := by
    exact_mod_cast hn
  have hray_mem : ((n : ℝ) • x + y) ∈ C :=
    nat_ray_point_mem_of_mem_recessionCone hC_convex hx hy n
  have hbounded_ray : ‖(n : ℝ) • x + y‖ ≤ R := hR _ hray_mem
  have htriangle : ‖(n : ℝ) • x‖ ≤ ‖(n : ℝ) • x + y‖ + ‖y‖ := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      norm_sub_le ((n : ℝ) • x + y) y
  have hscaled_norm : ‖(n : ℝ) • x‖ = (n : ℝ) * ‖x‖ := by
    simpa using norm_smul (n : ℝ) x
  have hlarge : R + ‖y‖ < (n : ℝ) * ‖x‖ := by
    exact (div_lt_iff₀ hx_norm_pos).mp hn'
  have hlower : R < ‖(n : ℝ) • x + y‖ := by
    have htriangle' : (n : ℝ) * ‖x‖ ≤ ‖(n : ℝ) • x + y‖ + ‖y‖ := by
      simpa [hscaled_norm] using htriangle
    linarith
  exact (not_lt_of_ge hbounded_ray) hlower

omit [NormedSpace ℝ 𝓗] [FiniteDimensional ℝ 𝓗] in
/-- An unbounded set contains a sequence whose `n`th term has norm strictly greater than `n + 1`. -/
private lemma exists_seq_mem_norm_gt_nat_succ_of_not_bounded {C : Set 𝓗}
    (hC_unbounded : ¬ Bornology.IsBounded C) :
    ∃ x : ℕ → 𝓗, (∀ n, x n ∈ C) ∧ ∀ n, (((n + 1 : ℕ) : ℝ)) < ‖x n‖ := by
  have hlarge : ∀ R : ℝ, ∃ z : 𝓗, z ∈ C ∧ R < ‖z‖ := by
    intro R
    by_contra hR
    apply hC_unbounded
    refine isBounded_iff_forall_norm_le.mpr ?_
    refine ⟨R, ?_⟩
    intro z hz
    by_contra hzR
    exact hR ⟨z, hz, lt_of_not_ge hzR⟩
  choose x hxC hxnorm using fun n : ℕ ↦ hlarge (((n + 1 : ℕ) : ℝ))
  exact ⟨x, hxC, hxnorm⟩

omit [NormedSpace ℝ 𝓗] [FiniteDimensional ℝ 𝓗] in
/-- Reciprocal norms converge to zero when the norm of each `n`th term is at least `n + 1`. -/
private lemma tendsto_zero_inv_norm_of_norm_ge_nat_succ {z : ℕ → 𝓗}
    (hz : ∀ n, (((n + 1 : ℕ) : ℝ)) ≤ ‖z n‖) :
    Tendsto (fun n ↦ ‖z n‖⁻¹) atTop (𝓝 (0 : ℝ)) := by
  have htail : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def] using (tendsto_inv_atTop_zero.comp hshift)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ inv_nonneg.mpr (norm_nonneg _)) ?_ htail
  filter_upwards with n
  have hnat_pos : 0 < (((n + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.succ_pos n
  have hnorm_pos : 0 < ‖z n‖ := lt_of_lt_of_le hnat_pos (hz n)
  have hinv : ‖z n‖⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by
    simpa [Nat.cast_add] using (inv_le_inv₀ hnorm_pos hnat_pos).mpr (hz n)
  simpa [one_div] using hinv

/-- A nonempty closed convex set in a finite-dimensional real normed space is bounded
if and only if its translation recession cone is the singleton `{0}`. -/
theorem isBounded_iff_translationRecessionCone_eq_singleton_zero
    (C : Set 𝓗) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    Bornology.IsBounded C ↔ translationRecessionCone C = ({0} : Set 𝓗) := by
  constructor
  · intro hC_bounded
    ext x
    constructor
    · intro hx
      -- A bounded set admits only the zero recession direction.
      simpa using eq_zero_of_mem_recessionCone_of_bounded hC_nonempty hC_bounded hC_convex hx
    · intro hx
      -- The zero vector is always a recession direction.
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact zero_mem_recessionCone C
  · intro hrec
    by_contra hC_unbounded
    rcases exists_seq_mem_norm_gt_nat_succ_of_not_bounded hC_unbounded with ⟨x, hxC, hnorm_lt⟩
    let u : ℕ → 𝓗 := fun n ↦ ‖x n‖⁻¹ • x n
    have hnorm_le : ∀ n, (((n + 1 : ℕ) : ℝ)) ≤ ‖x n‖ := fun n ↦ le_of_lt (hnorm_lt n)
    have hu_norm : ∀ n, ‖u n‖ = 1 := by
      intro n
      have htail_pos : 0 < (((n + 1 : ℕ) : ℝ)) := by
        exact_mod_cast Nat.succ_pos n
      have hnorm_pos : 0 < ‖x n‖ := lt_of_lt_of_le htail_pos (hnorm_le n)
      have hnorm_ne : ‖x n‖ ≠ 0 := ne_of_gt hnorm_pos
      simp [u, norm_smul, hnorm_ne]
    have hu_mem : ∀ n, u n ∈ Metric.closedBall (0 : 𝓗) 1 := by
      intro n
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp [hu_norm n]
    obtain ⟨y, -, φ, hφ, hφtendsto⟩ :=
      tendsto_subseq_of_bounded Metric.isBounded_closedBall hu_mem
    have hy_norm : ‖y‖ = 1 := by
      have hnorm_tendsto : Tendsto (fun n ↦ ‖u (φ n)‖) atTop (𝓝 ‖y‖) := hφtendsto.norm
      have hconst : Tendsto (fun n ↦ ‖u (φ n)‖) atTop (𝓝 (1 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        exact Eventually.of_forall fun n ↦ by simp [hu_norm (φ n)]
      exact tendsto_nhds_unique hnorm_tendsto hconst
    have hy_ne : y ≠ 0 := by
      intro hy_zero
      simp [hy_zero] at hy_norm
    have hnorm_subseq : ∀ n, (((n + 1 : ℕ) : ℝ)) ≤ ‖x (φ n)‖ := by
      intro n
      have hφ_le : n ≤ φ n := StrictMono.id_le hφ n
      have hstep : (((n + 1 : ℕ) : ℝ)) ≤ (((φ n + 1 : ℕ) : ℝ)) := by
        exact_mod_cast Nat.succ_le_succ hφ_le
      exact le_trans hstep (hnorm_le (φ n))
    have hα_tendsto :
        Tendsto (fun n ↦ ‖x (φ n)‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_zero_inv_norm_of_norm_ge_nat_succ hnorm_subseq
    have hy_ray : y ∈ rayRecessionCone ℝ C :=
      mem_recessionCone_of_tendsto_zero_smul hC_closed hC_convex
        (fun n ↦ hxC (φ n))
        (Eventually.of_forall fun n ↦ inv_nonneg.mpr (norm_nonneg (x (φ n))))
        hα_tendsto hφtendsto
    have hy_rec : y ∈ translationRecessionCone C := by
      rw [mem_translationRecessionCone_iff]
      rintro w hw
      rcases Set.mem_add.1 hw with ⟨d, hd, z, hz, rfl⟩
      rw [Set.mem_singleton_iff] at hd
      subst d
      simpa only [one_smul, add_comm] using
        (mem_rayRecessionCone_iff.mp hy_ray) hz 1 zero_le_one
    have hy_zero : y = 0 := by
      have hy_singleton : y ∈ ({0} : Set 𝓗) := by
        simpa [hrec] using hy_rec
      simpa using hy_singleton
    exact hy_ne hy_zero

end Set

/-- Every recession direction of a nonempty bounded set in a real normed space is zero. -/
lemma recessionCone_subset_singleton_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hCne : C.Nonempty) (hCbdd : Bornology.IsBounded C) :
    Set.rayRecessionCone ℝ C ⊆ {0} := by
  intro y hy
  by_contra hy0
  rcases hCne with ⟨x0, hx0⟩
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr (by simpa only [Set.mem_singleton_iff] using hy0)
  rcases hCbdd.subset_closedBall (0 : E) with ⟨R, hR⟩
  have hx0R : ‖x0‖ ≤ R := by
    have hx0mem : x0 ∈ Metric.closedBall (0 : E) R := hR hx0
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx0mem
  have hRnonneg : 0 ≤ R := le_trans (norm_nonneg _) hx0R
  set t : ℝ := (R + ‖x0‖ + 1) / ‖y‖
  have ht_nonneg : 0 ≤ t := by
    have hnum : 0 ≤ R + ‖x0‖ + 1 := by
      linarith [hRnonneg, norm_nonneg x0]
    exact div_nonneg hnum (le_of_lt hypos)
  have hx_t : x0 + t • y ∈ C := (Set.mem_rayRecessionCone_iff (R := ℝ)).mp hy hx0 t ht_nonneg
  have hx_t_R : ‖x0 + t • y‖ ≤ R := by
    have hx_t_mem : x0 + t • y ∈ Metric.closedBall (0 : E) R := hR hx_t
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx_t_mem
  have htriangle : ‖t • y‖ ≤ ‖x0 + t • y‖ + ‖x0‖ := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (norm_sub_le (x0 + t • y) x0)
  have hnorm_bound : ‖t • y‖ ≤ R + ‖x0‖ := by
    linarith [htriangle, hx_t_R]
  have hnorm_t : ‖t • y‖ = t * ‖y‖ := by
    calc
      ‖t • y‖ = ‖t‖ * ‖y‖ := norm_smul _ _
      _ = t * ‖y‖ := by
            simp [Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
  have hbound : t * ‖y‖ ≤ R + ‖x0‖ := by
    simpa [hnorm_t] using hnorm_bound
  have ht_eq : t * ‖y‖ = R + ‖x0‖ + 1 := by
    have hyne : ‖y‖ ≠ 0 := ne_of_gt hypos
    calc
      t * ‖y‖ = ((R + ‖x0‖ + 1) / ‖y‖) * ‖y‖ := by simp [t]
      _ = R + ‖x0‖ + 1 := by
            field_simp [hyne]
  have : (R + ‖x0‖ + 1 : ℝ) ≤ R + ‖x0‖ := by
    simpa [ht_eq] using hbound
  linarith

/-- A nonempty closed convex set in a finite-dimensional real normed space is bounded
if and only if its ray recession cone consists of zero alone. -/
theorem Set.isBounded_iff_rayRecessionCone_eq_singleton_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C) :
    Bornology.IsBounded C ↔ Set.rayRecessionCone ℝ C = {0} := by
  constructor
  · intro hb
    exact Set.Subset.antisymm (recessionCone_subset_singleton_of_bounded hCne hb)
      (Set.singleton_subset_iff.mpr Set.zero_mem_rayRecessionCone)
  · intro hcone
    by_contra hb
    obtain ⟨d, hd0, hd⟩ :=
      exists_nonzero_mem_recessionCone_of_unbounded hCne hCclosed hCconv hb
    rw [hcone, Set.mem_singleton_iff] at hd
    exact hd0 hd
