/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Legendre.StrictDuality
public import ReasLib.Analysis.Convex.SubdifferentialSum
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.Convex.Function.Pointwise

/-!
# Essential strict convexity of sums of conjugates

When the relative interiors of two proper convex functions' effective domains
meet, every point admitting a subgradient of the sum admits subgradients of
both summands. Under this qualification, adding a proper convex function to an
essentially strictly convex function preserves essential strict convexity.

For two proper convex functions on finite real coordinates, the sum of their
Fenchel conjugates is essentially strictly convex if the first function is
closed and essentially smooth and the conjugate domains satisfy the same
relative-interior qualification.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 26.
-/

@[expose] public noncomputable section

namespace ReasLib
open scoped Pointwise

/-- A common relative-interior point ensures that the domain of the sum's supporting slopes
is contained in both individual supporting-slope domains. -/
theorem subgradientDomain_add_subset_inter {n : ℕ} (p q : (Fin n → ℝ) → EReal)
    (hp : ProperConvexFunctionOn Set.univ p) (hq : ProperConvexFunctionOn Set.univ q)
    (hi : (intrinsicInterior ℝ (effective_domain p) ∩ intrinsicInterior ℝ (effective_domain q)).Nonempty) :
    {x | subgradientInequalitySet (p + q) x ≠ ∅} ⊆
      {x | subgradientInequalitySet p x ≠ ∅} ∩ {x | subgradientInequalitySet q x ≠ ∅} := by
  obtain ⟨z, hz, hw⟩ := hi
  have hzp := intrinsicInterior_subset hz
  have hzq := intrinsicInterior_subset hw
  have hzs : z ∈ effective_domain (p + q) :=
    mem_effective_domain_iff_ne_top.mpr (EReal.add_ne_top (mem_effective_domain_iff_ne_top.mp hzp)
      (mem_effective_domain_iff_ne_top.mp hzq))
  intro x hx
  change subgradientInequalitySet (p + q) x ≠ ∅ at hx
  rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain ⟨z,hzs⟩,
    Subdifferential.add_eq_of_intrinsicInterior p q x (fun y => hp.2.2 y trivial)
      (fun y => hq.2.2 y trivial) ((convexFunctionOn_univ_iff_is_convex_function _).1 hp.1)
      ((convexFunctionOn_univ_iff_is_convex_function _).1 hq.1) ⟨z,hz,hw⟩] at hx
  obtain ⟨_, ⟨u, hu, v, hv, rfl⟩⟩ := Set.nonempty_iff_ne_empty.mpr hx
  exact ⟨Set.nonempty_iff_ne_empty.mp ⟨u, (mem_subdifferential_iff_mem_inequalitySet.mp hu).2⟩,
    Set.nonempty_iff_ne_empty.mp ⟨v, (mem_subdifferential_iff_mem_inequalitySet.mp hv).2⟩⟩

/-- Adding a proper convex summand preserves essential strict convexity under the
relative-interior qualification for the two effective domains. -/
theorem IsEssentiallyStrictlyConvex.add_of_intrinsicInterior {n : ℕ} {p q : (Fin n → ℝ) → EReal}
    (hs : IsEssentiallyStrictlyConvex p) (hq : ProperConvexFunctionOn Set.univ q)
    (hi : (intrinsicInterior ℝ (effective_domain p) ∩ intrinsicInterior ℝ (effective_domain q)).Nonempty) :
    IsEssentiallyStrictlyConvex (p + q) := by
  classical
  have hp := hs.1
  obtain ⟨z, hz, hw⟩ := hi
  have hzp := mem_effective_domain_iff_ne_top.mp (intrinsicInterior_subset hz)
  have hzq := mem_effective_domain_iff_ne_top.mp (intrinsicInterior_subset hw)
  let F := ![p,q]
  have hF : ∀ i : Fin 2, ProperConvexFunctionOn Set.univ (F i) := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
  constructor
  · simpa [F,Fin.sum_univ_two,Pi.add_def] using (properConvexFunctionOn_sum_of_exists_ne_top hF
      ⟨z, by simpa [F,Fin.sum_univ_two] using EReal.add_ne_top hzp hzq⟩)
  intro C hC hc
  have hsub := hC.trans (subgradientDomain_add_subset_inter p q hp hq ⟨z,hz,hw⟩)
  have hstrict := hs.2 (fun x hx => (hsub hx).1) hc
  have fin {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} (hd : (effective_domain f).Nonempty)
      (hx : subgradientInequalitySet f x ≠ ∅) : f x ≠ ⊤ := by
    rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hd] at hx
    obtain ⟨u,hu⟩ := Set.nonempty_iff_ne_empty.mpr hx
    exact mem_effective_domain_iff_ne_top.mp (mem_subdifferential_iff_mem_inequalitySet.mp hu).1
  have hleft {x} (hx : x ∈ C) := fin ⟨z,intrinsicInterior_subset hz⟩ (hsub hx).1
  have hright {x} (hx : x ∈ C) := fin ⟨z,intrinsicInterior_subset hw⟩ (hsub hx).2
  have hconv : ConvexOn ℝ C (fun x => (q x).toReal) := by
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    exact (toReal_convexCombination_le hq ha hb hab (hright hx) (hright hy)).2
  apply (hstrict.add_convexOn hconv).congr
  intro x hx
  simp [EReal.toReal_add (hleft hx) (hp.2.2 x trivial) (hright hx) (hq.2.2 x trivial)]

/-- If the first of two proper convex functions is closed and essentially smooth, the sum
of their conjugates is essentially strictly convex under their common-domain qualification. -/
theorem essentiallyStrictlyConvex_conjugate_add {n : ℕ} (f g : (Fin n → ℝ) → EReal)
    (hf : IsJensenProperConvex f) (hl : LowerSemicontinuous f)
    (hg : IsJensenProperConvex g) (hs : IsEssentiallySmooth f)
    (hi : (euclideanRelativeInterior_fin n (effectiveDomain Set.univ (ERealConvex.fenchelConjugate f)) ∩
      euclideanRelativeInterior_fin n (effectiveDomain Set.univ (ERealConvex.fenchelConjugate g))).Nonempty) :
    IsEssentiallyStrictlyConvex (ERealConvex.fenchelConjugate f + ERealConvex.fenchelConjugate g) := by
  have hf' := properConvexFunctionOn_univ_of_jensen f hf
  have p := proper_fenchelConjugate_of_proper n hf'
  have q := proper_fenchelConjugate_of_proper n (properConvexFunctionOn_univ_of_jensen g hg)
  have hbi := fenchelConjugate_biconjugate_eq_of_closedConvex n f hl hf'.1 hf.1.1
  refine IsEssentiallyStrictlyConvex.add_of_intrinsicInterior ?_ q ?_
  · apply (essentiallyStrictlyConvex_iff_conjugate_essentiallySmooth _
        (ERealFunction.properJensenConvex_of_properConvexFunctionOn_univ _ p)
        (fenchelConjugate_closedConvex n f).1).2
    rwa [hbi]
  · simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior,
      effectiveDomain_univ_eq_effective_domain] using hi

end ReasLib
