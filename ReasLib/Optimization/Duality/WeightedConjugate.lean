/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Optimization.Duality.WeightedObjective
import ReasLib.Analysis.Convex.Conjugate.Envelope
import ReasLib.Analysis.Convex.Conjugate.Scaling
import ReasLib.Analysis.Convex.Conjugate.Sum
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Data.EReal.FiniteSum

/-!
# Effective domain of the conjugate of a weighted objective

Suppose the objective and constraint functions are proper convex and the
relative interior of the objective's effective domain is contained in that of
each constraint. For nonnegative multipliers, the conjugate of the weighted
objective is finite exactly on the Minkowski sum of the objective's conjugate
domain and the scaled conjugate domains of the constraints.

The proof uses attained infimal convolution of the conjugates under a common
relative interior condition. A zero multiplier contributes only the origin
to the domain sum, and a positive multiplier scales its constraint's
conjugate domain.
-/

public section

open scoped BigOperators

namespace ERealConvex

/-- Multiplication by a positive real scalar preserves the strict upper bound by `⊤`. -/
private lemma pos_mul_lt_top_iff {a : ℝ} (ha : 0 < a) (r : EReal) :
    (a : EReal) * r < ⊤ ↔ r < ⊤ := by
  have ha' : (0 : EReal) < (a : EReal) := EReal.coe_pos.mpr ha
  cases r using EReal.rec with
  | bot => simp [EReal.mul_bot_of_pos ha']
  | top => simp [EReal.mul_top_of_pos ha']
  | coe r => simp [← EReal.coe_mul]

/-- Multiplication by a positive real scalar preserves the effective domain. -/
private lemma effectiveDomain_pos_mul {n : ℕ} (g : (Fin n → ℝ) → EReal) {a : ℝ}
    (ha : 0 < a) :
    effectiveDomain Set.univ (fun x => (a : EReal) * g x) = effectiveDomain Set.univ g := by
  ext x
  simp [effectiveDomain_eq, pos_mul_lt_top_iff ha]

/-- A nonnegative real multiple of a proper convex function is proper convex. -/
private lemma properConvex_nonneg_mul {n : ℕ} {g : (Fin n → ℝ) → EReal}
    (hg : ProperConvexFunctionOn Set.univ g) {a : ℝ} (ha : 0 ≤ a) :
    ProperConvexFunctionOn Set.univ (fun x => (a : EReal) * g x) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using (properConvexFunctionOn_const (n := n) 0)
  · have hconv : ConvexFunctionOn Set.univ (fun x => (a : EReal) * g x) := by
      simpa only [Fin.sum_univ_one] using
        (convexFunctionOn_linearCombination_of_proper
          (f := fun _ : Fin 1 => g) (lam := fun _ => a) (fun _ => ha.le) (fun _ => hg))
    obtain ⟨x, hx⟩ := properConvexFunctionOn_effectiveDomain_nonempty hg
    rw [← effectiveDomain_pos_mul g ha] at hx
    obtain ⟨r, hr⟩ := hx
    exact ⟨hconv, ⟨(x, r), hr⟩, fun z hz => ereal_mul_ne_bot_of_pos ha (hg.2.2 z hz)⟩

/-- The conjugate domain of a nonnegative multiple of a proper convex function is the
image of its unscaled conjugate domain under multiplication by that scalar. -/
private lemma mem_effectiveDomain_conjugate_nonneg_mul {n : ℕ} {g : (Fin n → ℝ) → EReal}
    (hg : ProperConvexFunctionOn Set.univ g) {a : ℝ} (ha : 0 ≤ a) (z : Fin n → ℝ) :
    z ∈ effectiveDomain Set.univ (fenchelConjugate (fun x => (a : EReal) * g x)) ↔
      ∃ y ∈ effectiveDomain Set.univ (fenchelConjugate g), a • y = z := by
  have hgStar := proper_fenchelConjugate_of_proper n hg
  rcases ha.eq_or_lt with rfl | ha
  · have hzero :
        z ∈ effectiveDomain Set.univ
          (fenchelConjugate (fun x => ((0 : ℝ) : EReal) * g x)) ↔ z = 0 := by
      simp only [EReal.coe_zero, zero_mul, fenchelConjugate_const_zero, effectiveDomain_eq,
        Set.mem_ofPred_eq, Set.mem_univ, true_and]
      by_cases hz : z = 0
      · simp [hz]
      · simp [extendedIndicator_of_not_mem, hz]
    rw [hzero]
    constructor
    · rintro rfl
      obtain ⟨y, hy⟩ := properConvexFunctionOn_effectiveDomain_nonempty hgStar
      exact ⟨y, hy, zero_smul ℝ y⟩
    · rintro ⟨y, _, rfl⟩
      exact zero_smul ℝ y
  · simp only [(fenchelConjugate_scaling g hg ha.le).1, effectiveDomain_eq,
      Set.mem_ofPred_eq, Set.mem_univ, true_and, rightScalarMultiple_pos hgStar.1 ha,
      pos_mul_lt_top_iff ha]
    constructor
    · intro hz
      refine ⟨a⁻¹ • z, ?_, by simp [smul_smul, ha.ne']⟩
      simpa [effectiveDomain_eq] using hz
    · rintro ⟨y, hy, rfl⟩
      simpa [smul_smul, ha.ne', effectiveDomain_eq] using hy

/-- Suppose the objective and the constraints are proper convex functions and the relative
interior of the objective's effective domain lies in that of each constraint. For nonnegative
multipliers, the Fenchel conjugate of the weighted objective is below `⊤` at `p` exactly when
`p` is the sum of a vector in the objective's conjugate domain and the weighted constraint
vectors from their respective conjugate domains. -/
theorem fenchelConjugate_lt_top_weightedObjective_iff
    {m n : ℕ} (f0 : (Fin n → ℝ) → EReal) (f : Fin m → (Fin n → ℝ) → EReal)
    (hf0 : ProperConvexFunctionOn Set.univ f0)
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i))
    (hri : ∀ i, euclideanRelativeInterior_fin n (effectiveDomain Set.univ f0) ⊆
      euclideanRelativeInterior_fin n (effectiveDomain Set.univ (f i)))
    (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) (p : Fin n → ℝ) :
    fenchelConjugate (ordinaryConvexProgramWeightedObjective f0 f u) p < ⊤ ↔
      ∃ y0 ∈ effectiveDomain Set.univ (fenchelConjugate f0),
        ∃ y : Fin m → Fin n → ℝ,
          (∀ i, y i ∈ effectiveDomain Set.univ (fenchelConjugate (f i))) ∧
          y0 + ∑ i, u i • y i = p := by
  classical
  let g (i : Fin m) (x : Fin n → ℝ) : EReal := (u i : EReal) * f i x
  let F : Fin (m + 1) → (Fin n → ℝ) → EReal := Fin.cases f0 g
  have hsum : (fun x => ∑ j, F j x) = ordinaryConvexProgramWeightedObjective f0 f u := by
    funext x
    simp [F, g, Fin.sum_univ_succ, ordinaryConvexProgramWeightedObjective]
  have hF : ∀ j, ProperConvexFunctionOn Set.univ (F j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [F] using hf0
    · simpa [F, g] using properConvex_nonneg_mul (hf i) (hu i)
  have hri0 : (euclideanRelativeInterior_fin n (effectiveDomain Set.univ f0)).Nonempty := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact (intrinsicInterior_nonempty (effectiveDomain_convex hf0.1)).mpr
      (properConvexFunctionOn_effectiveDomain_nonempty hf0)
  obtain ⟨x, hx⟩ := hri0
  have hxF : ∀ j, x ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ (F j)) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [F] using hx
    · change x ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ (g i))
      rcases (hu i).eq_or_lt with hzero | hpos
      · have hdom : effectiveDomain Set.univ (g i) = Set.univ := by
          ext z
          simp [g, ← hzero, effectiveDomain_eq]
        rw [hdom, euclideanRelativeInterior_fin_eq_intrinsicInterior]
        exact interior_subset_intrinsicInterior (𝕜 := ℝ) (by simp)
      · rw [show g i = fun z => (u i : EReal) * f i z from rfl, effectiveDomain_pos_mul _ hpos]
        exact hri i hx
  let e := EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)
  have hpreimage (A : Set (Fin n → ℝ)) :
      (WithLp.ofLp ⁻¹' A : Set (EuclideanSpace ℝ (Fin n))) = e.symm '' A := by
    ext z
    constructor
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      change e (e.symm w) ∈ A
      simpa only [e.apply_symm_apply] using hw
  obtain ⟨heq, hattain⟩ := conjugate_sum_eq_infConv_of_common_ri F hF
    ⟨e.symm x, Set.mem_iInter.mpr fun j => by
      rw [hpreimage]
      exact mem_euclideanRelativeInterior_fin_iff.mp (hxF j)⟩
  rw [← hsum, heq]
  constructor
  · intro hp
    rcases hattain p with htop | ⟨z, hzsum, hzval⟩
    · exact (ne_of_lt hp htop).elim
    have hzdom (j : Fin (m + 1)) : z j ∈ effectiveDomain Set.univ (fenchelConjugate (F j)) := by
      rw [effectiveDomain_eq]
      refine ⟨Set.mem_univ _, lt_top_iff_ne_top.mpr ?_⟩
      intro hj
      have htop := sum_eq_top_of_term_top Finset.univ
        (fun k => fenchelConjugate (F k) (z k)) (Finset.mem_univ j) hj
        (fun k _ => (proper_fenchelConjugate_of_proper n (hF k)).2.2 _ (Set.mem_univ _))
      exact ne_of_lt hp (hzval.symm.trans htop)
    have hy (i : Fin m) :
        ∃ y ∈ effectiveDomain Set.univ (fenchelConjugate (f i)), u i • y = z i.succ :=
      (mem_effectiveDomain_conjugate_nonneg_mul (hf i) (hu i) (z i.succ)).mp
        (by simpa [F, g] using hzdom i.succ)
    choose y hydom hysum using hy
    refine ⟨z 0, by simpa [F] using hzdom 0, y, hydom, ?_⟩
    simpa only [Fin.sum_univ_succ, hysum] using hzsum
  · rintro ⟨y0, hy0, y, hy, hysum⟩
    let z : Fin (m + 1) → Fin n → ℝ := Fin.cases y0 (fun i => u i • y i)
    have hzsum : (∑ j, z j) = p := by
      simpa [z, Fin.sum_univ_succ] using hysum
    have hzdom : ∀ j, z j ∈ effectiveDomain Set.univ (fenchelConjugate (F j)) := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [F, z] using hy0
      · simpa [F, z, g] using
          (mem_effectiveDomain_conjugate_nonneg_mul (hf i) (hu i) (u i • y i)).mpr
            ⟨y i, hy i, rfl⟩
    have hle : infimalConvolutionFamily (fun j => fenchelConjugate (F j)) p ≤
        ∑ j, fenchelConjugate (F j) (z j) := by
      rw [infimalConvolutionFamily_apply]
      exact sInf_le ⟨z, hzsum, rfl⟩
    refine hle.trans_lt (ereal_sum_lt_top Finset.univ _ fun j _ => ?_)
    simpa [effectiveDomain_eq] using hzdom j

end ERealConvex
