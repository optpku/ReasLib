/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.Volume.Finite
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Multiplicative Brunn–Minkowski for open sets in real coordinate space

Approximate compact subsets of each open set from outside by a finite union
of half-open boxes still inside the open set. Regularity and continuity of
the weighted geometric mean give the open-set inequality.
-/

public section

noncomputable section

open Set MeasureTheory BoxIntegral
open scoped ENNReal Topology

namespace BrunnMinkowski

variable {ι : Type*} [Fintype ι]

open Filter Metric

variable {A B C : Set (ι → ℝ)}

private def cube (x : ι → ℝ) (d : ℝ) : Set (ι → ℝ) :=
  univ.pi fun i => Ioc (x i - d) (x i + d)

private theorem ball_subset_cube (x : ι → ℝ) {d : ℝ} (hd : 0 < d) :
    ball x d ⊆ cube x d := by
  rw [ball_pi x hd]
  intro y hy
  refine mem_univ_pi.mpr fun i => ?_
  have hi := mem_univ_pi.mp hy i
  rw [Real.ball_eq_Ioo] at hi
  exact ⟨hi.1, hi.2.le⟩

private theorem cube_subset_ball (x : ι → ℝ) {d : ℝ} (hd : 0 < d) :
    cube x (d/2) ⊆ ball x d := by
  rw [ball_pi x hd]
  intro y hy
  refine mem_univ_pi.mpr fun i => ?_
  rw [Real.ball_eq_Ioo]
  obtain ⟨hl, hu⟩ := mem_univ_pi.mp hy i
  constructor <;> linarith

/-- Approximate a compact subset from above by a grid inside a prescribed open set. -/
theorem compact_grid {K : Set (ι → ℝ)} (hK : IsCompact K) (hA : IsOpen A) (hKA : K ⊆ A) :
    ∃ (s : Finset (ι × ℝ)) (P : Set (ι → ℝ)), Grid s P ∧ K ⊆ P ∧ P ⊆ A := by
  classical
  choose d hd hsub using fun x : K => isOpen_iff.mp hA x.val (hKA x.property)
  obtain ⟨u, hcover⟩ := hK.elim_finite_subcover (fun x : K => ball x.val (d x / 2))
    (fun _ => isOpen_ball) fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hd _))⟩
  obtain ⟨R, hR, hb⟩ := hK.isBounded.subset_ball_lt 0 0
  let I : WithBot (Box ι) := Box.mk' (fun _ => -R) (fun _ => R)
  let s := u.biUnion fun x => Finset.univ.biUnion fun i : ι =>
    {(i, x.val i - d x/2), (i, x.val i + d x/2)}
  let P := (I : Set (ι → ℝ)) ∩ ⋃ x ∈ u, cube x.val (d x / 2)
  refine ⟨s, P, ⟨I, inter_subset_left, ?_⟩, ?_, ?_⟩
  · intro y hy z hz he
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy.2
    refine ⟨hz, mem_iUnion₂.mpr ⟨x, hx, mem_univ_pi.mpr fun i => ?_⟩⟩
    have h1 : (i, x.val i - d x / 2) ∈ s :=
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩
    have h2 : (i, x.val i + d x / 2) ∈ s :=
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩
    obtain ⟨hl,hu⟩ := mem_univ_pi.mp hxy i
    exact ⟨lt_of_not_ge (fun h => hl.not_ge ((he _ h1).mpr h)), (he _ h2).mp hu⟩
  · intro y hy
    have hI : (I : Set (ι → ℝ)) = cube 0 R := by simp [I, cube, Box.coe_mk']
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hcover hy)
    exact ⟨hI.symm ▸ ball_subset_cube _ hR (hb hy),
      mem_iUnion₂.mpr ⟨x, hx, ball_subset_cube _ (half_pos (hd x)) hxy⟩⟩
  · intro y hy
    obtain ⟨x, _, hxy⟩ := mem_iUnion₂.mp hy.2
    exact hsub x (cube_subset_ball _ (hd x) hxy)

private theorem grid_limit (hA : IsOpen A) (hfin : volume A ≠ ⊤) {a : ℝ}
    (ha : 0 < a) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hg : ∀ {s : Finset (ι × ℝ)} {P}, Grid s P → P ⊆ A → volume.real P ^ a * X ≤ Y) :
    volume.real A ^ a * X ≤ Y := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := A)) with h | h
  · rwa [← h, Real.zero_rpow ha.ne', zero_mul]
  have ht : Tendsto (fun r : ℝ => r ^ a * X) (𝓝[<] (volume.real A))
      (𝓝 (volume.real A ^ a * X)) :=
    ((Real.continuousAt_rpow_const _ _ (.inr ha.le)).tendsto.mono_left nhdsWithin_le_nhds).mul
      tendsto_const_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with r hr hr0
  obtain ⟨K, hk, hK, hv⟩ := hA.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal hr0.le hfin).mpr hr)
  obtain ⟨s, P, hp, hkp, hpa⟩ := compact_grid hK hA hk
  have hle : r ≤ volume.real P :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr0.le (measure_ne_top_of_subset hpa hfin)).mp
      (hv.trans_le (measure_mono hkp)) |>.le
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr0.le hle ha.le) hx).trans (hg hp hpa)

/-- Multiplicative Brunn–Minkowski. The target may be any set of finite volume
containing all indicated combinations. -/
theorem open_bound (hA : IsOpen A) (hB : IsOpen B)
    (hfA : volume A ≠ ⊤) (hfB : volume B ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hC : volume C ≠ ⊤) (hm : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    volume.real A ^ a * volume.real B ^ b ≤ volume.real C := by
  refine grid_limit hA hfA ha (Real.rpow_nonneg measureReal_nonneg _) measureReal_nonneg ?_
  intro s P hp hpa
  rw [mul_comm]
  refine grid_limit hB hfB hb (Real.rpow_nonneg measureReal_nonneg _) measureReal_nonneg ?_
  intro t Q hq hqb
  rw [mul_comm]
  exact grid_bound hp hq (measure_ne_top_of_subset hpa hfA)
    (measure_ne_top_of_subset hqb hfB) ha hb hab hC fun x hx y hy => hm x (hpa hx) y (hqb hy)

end BrunnMinkowski
