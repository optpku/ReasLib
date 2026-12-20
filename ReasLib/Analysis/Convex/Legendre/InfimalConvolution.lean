/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Legendre.Subdifferential
public import ReasLib.Analysis.Convex.Conjugate.Sum
public import ReasLib.Analysis.Convex.ProperFunctionOn.Jensen
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.Convex.Function.Pointwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Essential smoothness of infimal convolutions

At an optimal decomposition with finite second summand, each supporting slope
of the infimal convolution also supports the first summand at its component
of the decomposition. For two closed proper convex functions on finite real
coordinates, the infimal convolution is essentially smooth if the first
function is essentially smooth and the relative interiors of the two
conjugate domains intersect.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 26.
-/

@[expose] public noncomputable section
namespace ReasLib

/-- At a finite optimal split, each supporting slope of an infimal convolution supports
its first summand. The other summand is fixed along all comparison displacements. -/
theorem subgradient_infimalConvolution_subset_left {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f g : X → EReal} {x y : X} (hy : g y ≠ ⊤) (hy' : g y ≠ ⊥)
    (hopt : infimal_convolution f g x = f (x - y) + g y) :
    subgradientInequalitySet (infimal_convolution f g) x ⊆ subgradientInequalitySet f (x - y) := by
  intro u hu z
  have hsupport := hu (z + y)
  have hle : infimal_convolution f g (z + y) ≤ f z + g y := by
    simpa only [infimal_convolution, add_sub_cancel_left] using
      (iInf_le (fun w : X ↦ f w + g (z + y - w)) z)
  rw [hopt, show z + y - x = z - (x - y) by abel] at hsupport
  have h := hsupport.trans hle
  rw [← EReal.coe_toReal hy hy'] at h
  apply (EReal.addLECancellable_coe (g y).toReal).add_le_add_iff_right.mp
  simpa only [add_right_comm] using h

/-- Infimal convolution preserves essential smoothness of the first closed proper convex
summand when the relative interiors of the two conjugate domains intersect. -/
theorem essentiallySmooth_infimalConvolution {n : ℕ} (f g : (Fin n → ℝ) → EReal)
    (hf : IsJensenProperConvex f) (hlf : LowerSemicontinuous f)
    (hg : IsJensenProperConvex g) (hlg : LowerSemicontinuous g) (hs : IsEssentiallySmooth f)
    (hri : (euclideanRelativeInterior_fin n (effectiveDomain Set.univ (ERealConvex.fenchelConjugate f)) ∩
      euclideanRelativeInterior_fin n (effectiveDomain Set.univ (ERealConvex.fenchelConjugate g))).Nonempty) :
    IsEssentiallySmooth (infimal_convolution f g) := by
  classical
  let p := ERealConvex.fenchelConjugate f
  let q := ERealConvex.fenchelConjugate g
  let pq := fun z ↦ p z + q z
  have hpf := properConvexFunctionOn_univ_of_jensen f hf
  have hpg := properConvexFunctionOn_univ_of_jensen g hg
  have hp := proper_fenchelConjugate_of_proper n hpf
  have hq := proper_fenchelConjugate_of_proper n hpg
  obtain ⟨z, hz, hz'⟩ := hri
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have interior_mem {s : Set (Fin n → ℝ)} (h : z ∈ euclideanRelativeInterior_fin n s) :
      e z ∈ euclideanRelativeInterior n (WithLp.ofLp ⁻¹' s) := by
    have he : e '' s = WithLp.ofLp ⁻¹' s := by
      ext w
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hw
        exact ⟨w.ofLp, hw, rfl⟩
    rw [← he]
    exact mem_euclideanRelativeInterior_fin_iff.mp h
  have hi := ERealConvex.conjugate_add_eq_infConv_of_common_ri p q hp hq
    ⟨e z, interior_mem hz, interior_mem hz'⟩
  have hbp : ERealConvex.fenchelConjugate p = f :=
    fenchelConjugate_biconjugate_eq_of_closedConvex n f hlf hpf.1 hf.1.1
  have hbq : ERealConvex.fenchelConjugate q = g :=
    fenchelConjugate_biconjugate_eq_of_closedConvex n g hlg hpg.1 hg.1.1
  rw [hbp, hbq] at hi
  have hsum : ProperConvexFunctionOn Set.univ pq := by
    let F := ![p,q]
    have hF : ∀ i : Fin 2, ProperConvexFunctionOn Set.univ (F i) := by
      intro i
      fin_cases i
      · exact hp
      · exact hq
    have hfin {a : (Fin n → ℝ) → EReal} (h : z ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ a)) :
        a z ≠ ⊤ :=
      mem_effectiveDomain_imp_ne_top ((euclideanRelativeInterior_subset_closure n _).1 (interior_mem h))
    have hne := EReal.add_ne_top (hfin hz) (hfin hz')
    simpa [F,pq,Fin.sum_univ_two] using
      (properConvexFunctionOn_sum_of_exists_ne_top hF ⟨z, by simpa [F,Fin.sum_univ_two] using hne⟩)
  have hproper : IsJensenProperConvex (infimal_convolution f g) := by
    rw [← hi.1]
    exact ERealFunction.properJensenConvex_of_properConvexFunctionOn_univ _
      (proper_fenchelConjugate_of_proper n hsum)
  have hl : LowerSemicontinuous (infimal_convolution f g) := by
    rw [← hi.1]
    exact (fenchelConjugate_closedConvex n pq).1
  apply (subgradient_rightUnique_iff_essentiallySmooth _ hproper hl).mp
  intro x u w hu hw
  have hdom : (effective_domain (infimal_convolution f g)).Nonempty := by
    obtain ⟨z, hz⟩ := hproper.1.2
    exact ⟨z, mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hz)⟩
  have hx := (mem_subdifferential_iff_mem_inequalitySet.mp
    ((subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hdom x) ▸ hu)).1
  have hxfin := (mem_effective_domain.mp hx).ne
  obtain htop | ⟨y, hopt⟩ := hi.2 x
  · exact False.elim (hxfin htop)
  have hy : g y ≠ ⊤ := by
    intro hh
    rw [hh, EReal.add_top_of_ne_bot (hf.1.1 _)] at hopt
    exact hxfin hopt
  have hsub := subgradient_infimalConvolution_subset_left hy (hg.1.1 y) hopt
  exact (subgradient_rightUnique_iff_essentiallySmooth f hf hlf).mpr hs (hsub hu) (hsub hw)

end ReasLib
