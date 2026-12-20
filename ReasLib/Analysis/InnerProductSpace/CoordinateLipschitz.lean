/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.ClosedBox
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import Mathlib.Topology.MetricSpace.Lipschitz
public import ReasLib.Analysis.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coordinate Lipschitz bounds in Euclidean space

Transporting a real-valued function to its coordinate domain gives a
Lipschitz condition measured by the coordinate `ℓ∞` norm. On the unit cube
this condition defines the class `𝒫∞[n, L]`.

For a Euclidean-valued map, the sum of finitely many coordinate Lipschitz
constants gives a Lipschitz constant in the Euclidean norm. This estimate
also yields local Lipschitz bounds for the assembled map and for its
composition with a locally Lipschitz real-valued function.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 1.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 14.
-/

public section

/-- A real-valued function on a finite-dimensional Euclidean space is `L`-Lipschitz
after transport to the coordinate image of a set exactly when its absolute increments
on the set are bounded by `L` times the coordinate `ℓ∞` norm of the displacement. -/
theorem EuclideanSpace.lipschitzOnWith_coordImage_iff {ι : Type*} [Fintype ι]
    {s : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ} {L : NNReal} :
    LipschitzOnWith L (f ∘ (EuclideanSpace.equiv ι ℝ).symm)
        (EuclideanSpace.equiv ι ℝ '' s) ↔
      ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ (L : ℝ) * EuclideanSpace.lInfNorm (x - y) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  constructor
  · intro hf x hx y hy
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, Real.dist_eq,
      dist_eq_norm, Real.norm_eq_abs, linftyNorm_eq_coordNorm, map_sub] using
      hf (EuclideanSpace.equiv ι ℝ x) ⟨x, hx, rfl⟩ (EuclideanSpace.equiv ι ℝ y) ⟨y, hy, rfl⟩
  · rintro hf _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, Real.dist_eq,
      dist_eq_norm, Real.norm_eq_abs, linftyNorm_eq_coordNorm, map_sub] using hf x hx y hy

/-- The class `𝒫∞[n, L]` of real-valued objectives on Euclidean space that are
`L`-Lipschitz on the unit cube `[0,1]^n` in the coordinate `ℓ∞` geometry. The
Lipschitz bound is imposed on the objective transported to the coordinate cube. -/
@[expose] def linftyLipschitzClass (n : ℕ) (L : NNReal) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {f | LipschitzOnWith L (f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)
      (Set.Icc (0 : Fin n → ℝ) 1)}

notation "𝒫∞[" n ", " L "]" => linftyLipschitzClass n L

variable {n : ℕ}

/-- An objective belongs to `𝒫∞[n, L]` exactly when its coordinate transport satisfies
`LipschitzOnWith L` on the pointwise closed interval from zero to one. -/
theorem mem_linftyLipschitzClass_iff_lipschitzOnWith
    {L : NNReal} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    f ∈ 𝒫∞[n, L] ↔ LipschitzOnWith L (f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)
      (Set.Icc (0 : Fin n → ℝ) 1) := by
  rfl

/-- The coordinates of a Euclidean vector belong to the pointwise interval from zero
to one exactly when the vector belongs to the closed unit cube. -/
private theorem coordEquiv_mem_coordBox_iff {x : EuclideanSpace ℝ (Fin n)} :
    EuclideanSpace.equiv (Fin n) ℝ x ∈ Set.Icc (0 : Fin n → ℝ) 1 ↔
      x ∈ EuclideanSpace.zeroOneBox n := by
  constructor
  · intro hx
    exact EuclideanSpace.mem_zeroOneBox_iff.mpr fun i ↦ ⟨hx.1 i, hx.2 i⟩
  · intro hx
    have h := EuclideanSpace.mem_zeroOneBox_iff.mp hx
    exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩

/-- Membership in `𝒫∞[n, L]` is exactly the absolute-increment bound by `L` times
the coordinate `ℓ∞` distance for every pair of points in the closed unit cube. -/
@[simp] theorem mem_linftyLipschitzClass_iff {L : NNReal} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    f ∈ 𝒫∞[n, L] ↔
      ∀ x ∈ EuclideanSpace.zeroOneBox n, ∀ y ∈ EuclideanSpace.zeroOneBox n,
        |f x - f y| ≤ (L : ℝ) * EuclideanSpace.lInfNorm (x - y) := by
  have hbox : EuclideanSpace.equiv (Fin n) ℝ '' EuclideanSpace.zeroOneBox n =
      Set.Icc (0 : Fin n → ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact coordEquiv_mem_coordBox_iff.mpr hx
    · intro hz
      let e := EuclideanSpace.equiv (Fin n) ℝ
      refine ⟨e.symm z, coordEquiv_mem_coordBox_iff.mp ?_, e.apply_symm_apply z⟩
      simpa only [show EuclideanSpace.equiv (Fin n) ℝ (e.symm z) = z from
        e.apply_symm_apply z] using hz
  rw [mem_linftyLipschitzClass_iff_lipschitzOnWith, ← hbox,
    EuclideanSpace.lipschitzOnWith_coordImage_iff]

/-- An objective in `𝒫∞[n, L]` has absolute increment at most `L` times the coordinate
`ℓ∞` distance between any two points in the closed unit cube. -/
theorem abs_sub_le_mul_linftyNorm
    {L : NNReal} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ 𝒫∞[n, L])
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ EuclideanSpace.zeroOneBox n)
    (hy : y ∈ EuclideanSpace.zeroOneBox n) :
    |f x - f y| ≤ (L : ℝ) * EuclideanSpace.lInfNorm (x - y) := by
  exact mem_linftyLipschitzClass_iff.mp hf x hx y hy

section

open scoped BigOperators Topology

variable {E : Type*} [PseudoMetricSpace E]

/-- Coordinatewise Lipschitz control on a set gives a single
Euclidean-valued Lipschitz bound with constant `∑ i, K i`. -/
lemma lipschitzOnWith_euclidean_of_components
    {s : Set E} (h : E → EuclideanSpace ℝ (Fin n)) (K : Fin n → NNReal)
    (hK : ∀ i : Fin n, LipschitzOnWith (K i) (fun y ↦ h y i) s) :
    LipschitzOnWith (∑ i, K i) h s := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro y hy z hz
  have hcoord : ∀ i : Fin n, dist (h y i) (h z i) ≤ (K i : ℝ) * dist y z := by
    intro i
    exact (hK i).dist_le_mul y hy z hz
  have hsq :
      ∑ i : Fin n, dist (h y i) (h z i) ^ 2 ≤
        (((∑ i : Fin n, (K i : ℝ)) * dist y z) ^ 2) := by
    have hsq_coord :
        ∑ i : Fin n, dist (h y i) (h z i) ^ 2 ≤
          ∑ i : Fin n, (((K i : ℝ) * dist y z) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hleft_nonneg : 0 ≤ dist (h y i) (h z i) := dist_nonneg
      have hright_nonneg : 0 ≤ (K i : ℝ) * dist y z := by positivity
      nlinarith [hcoord i, hleft_nonneg, hright_nonneg]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (K i : ℝ) * dist y z := by
      intro i _
      positivity
    have hsq_sum :
        ∑ i : Fin n, (((K i : ℝ) * dist y z) ^ 2) ≤
          (∑ i : Fin n, (K i : ℝ) * dist y z) ^ 2 := by
      simpa using
        (Finset.sum_sq_le_sq_sum_of_nonneg
          (s := Finset.univ) (f := fun i : Fin n ↦ (K i : ℝ) * dist y z) hnonneg)
    calc
      ∑ i : Fin n, dist (h y i) (h z i) ^ 2
          ≤ ∑ i : Fin n, (((K i : ℝ) * dist y z) ^ 2) := hsq_coord
      _ ≤ (∑ i : Fin n, (K i : ℝ) * dist y z) ^ 2 := hsq_sum
      _ = (((∑ i : Fin n, (K i : ℝ)) * dist y z) ^ 2) := by
        rw [Finset.sum_mul]
  rw [EuclideanSpace.dist_eq]
  have hnonneg_rhs : 0 ≤ ((↑(∑ i : Fin n, K i) : ℝ) * dist y z) := by
    positivity
  have hsq' :
      ∑ i : Fin n, dist (h y i) (h z i) ^ 2 ≤
        (↑(∑ i : Fin n, K i) * dist y z) ^ 2 := by
    simpa [NNReal.coe_sum] using hsq
  -- Compare the Euclidean distance to the square of the summed coordinatewise bound.
  exact Real.sqrt_le_iff.mpr ⟨hnonneg_rhs, hsq'⟩

/-- Finitely many locally Lipschitz coordinate maps assemble
to a locally Lipschitz map into Euclidean space. -/
lemma locallyLipschitzAt_euclidean_of_components
    (h : E → EuclideanSpace ℝ (Fin n)) (x : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x) :
    LocallyLipschitzAt h x := by
  choose K s hs hK using fun i ↦
    locallyLipschitzAt_iff_exists_lipschitzOnWith_nhds.mp (h_local_h i)
  have hS : (⋂ i, s i) ∈ 𝓝 x := Filter.iInter_mem.mpr hs
  refine locallyLipschitzAt_iff_exists_lipschitzOnWith_nhds.mpr ⟨∑ i, K i, ⋂ i, s i, hS, ?_⟩
  exact lipschitzOnWith_euclidean_of_components h K fun i ↦
    (hK i).mono (Set.iInter_subset s i)

/-- If every component of `h : E → ℝ^n` is Lipschitz near `x` and
`g : ℝ^n → ℝ` is Lipschitz near `h x`, then the composite `g ∘ h` is Lipschitz near `x`. -/
theorem locallyLipschitzAt_comp_of_components
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x)
    (h_local_g : LocallyLipschitzAt g (h x)) :
    LocallyLipschitzAt (fun y ↦ g (h y)) x := by
  exact h_local_g.comp (locallyLipschitzAt_euclidean_of_components h x h_local_h)

end
