/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.RecessionFunction.FeasibleRay
public import ReasLib.Analysis.Convex.Polyhedral.Function
import ReasLib.Analysis.Convex.Polyhedral.Function.EpigraphRepresentations
import ReasLib.Analysis.Convex.Polyhedral.LinearMap
import ReasLib.Analysis.Convex.MatrixPolyhedron.ClosedSum

/-!
# Attainment on polyhedral feasible sets

A polyhedral or finitely generated convex extended-real objective attains its
infimum on a nonempty polyhedral feasible set whenever it has a real lower
bound there. The module also proves attainment for closed proper convex
objectives that are affine along the lines parallel to their recession
directions. In both results, closedness of the set of feasible epigraph
heights gives a minimizer.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 27.
-/

public section

open scoped Pointwise

namespace ERealFunction

private theorem exists_min_of_closed_feasible_heights
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (hCne : C.Nonempty) (hbounded : HasRealLowerBoundOn h C)
    (hclosed : IsClosed {r : ℝ | ∃ x ∈ C, h x ≤ (r : EReal)}) :
    ∃ x : C, h x = ⨅ y : C, h y := by
  let H : Set ℝ := {r : ℝ | ∃ x ∈ C, h x ≤ (r : EReal)}
  obtain ⟨m, hm⟩ := hbounded
  have height_mem (x : C) (htop : h x ≠ ⊤) : (h x).toReal ∈ H := by
    have hbot : h x ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe m) (hm x x.property)).ne'
    exact ⟨x, x.property, (EReal.coe_toReal htop hbot).ge⟩
  by_cases hne : H.Nonempty
  · have hbelow : BddBelow H := ⟨m, by
      rintro r ⟨x, hx, hr⟩
      exact EReal.coe_le_coe_iff.mp ((hm x hx).trans hr)⟩
    obtain ⟨x, hx, hxr⟩ := hclosed.csInf_mem hne hbelow
    refine ⟨⟨x, hx⟩, le_antisymm (le_iInf fun y : C => ?_) (iInf_le (fun y : C => h y) ⟨x, hx⟩)⟩
    by_cases hy : h y = ⊤
    · rw [hy]
      exact le_top
    · have hybot : h y ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe m) (hm y y.property)).ne'
      calc
        h x ≤ ((sInf H : ℝ) : EReal) := hxr
        _ ≤ ((h y).toReal : EReal) :=
          EReal.coe_le_coe_iff.mpr (csInf_le hbelow (height_mem y hy))
        _ = h y := EReal.coe_toReal hy hybot
  · have hall (x : C) : h x = ⊤ := by
      by_contra hx
      exact hne ⟨_, height_mem x hx⟩
    obtain ⟨x, hx⟩ := hCne
    refine ⟨⟨x, hx⟩, le_antisymm (le_iInf fun y : C => ?_) (iInf_le (fun y : C => h y) ⟨x, hx⟩)⟩
    change h (⟨x, hx⟩ : C) ≤ h y
    rw [hall y]
    exact le_top

/-- A closed proper convex extended-real function that is affine along full lines parallel to
every recession direction attains its infimum on each nonempty polyhedral feasible set on
which it has a real lower bound. -/
theorem exists_min_on_polyhedral_of_affine_recession
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hclosed : ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (haffine : EveryRecessionDirectionIsAffine h)
    (C : Set (Fin n → ℝ)) (hCne : Set.Nonempty C)
    (hCpoly : IsPolyhedralConvexSet n C) (hbounded : HasRealLowerBoundOn h C) :
    ∃ x : C, h x = ⨅ y : C, h y := by
  apply exists_min_of_closed_feasible_heights h C hCne hbounded
  let H : Set ℝ := {r : ℝ | ∃ x ∈ C, h x ≤ (r : EReal)}
  change IsClosed H
  by_cases hne : H.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isClosed_empty
  obtain ⟨r₀, x₀, hx₀C, hx₀r⟩ := hne
  have hx₀top : h x₀ < ⊤ := hx₀r.trans_lt (EReal.coe_lt_top r₀)
  let e := prodLinearEquiv_append_coord n
  let j := e.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) ℝ)
  let P := j '' C
  let E := e '' epigraph Set.univ h
  have memP (x : Fin n → ℝ) (r : ℝ) : e (x, r) ∈ P ↔ x ∈ C ∧ r = 0 := by
    constructor
    · rintro ⟨z, hz, heq⟩
      have hp : (z, (0 : ℝ)) = (x, r) := e.injective heq
      have hzx : z = x := congrArg Prod.fst hp
      exact ⟨hzx ▸ hz, (congrArg Prod.snd hp).symm⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have memE (x : Fin n → ℝ) (r : ℝ) : e (x, r) ∈ E ↔ h x ≤ (r : EReal) := by
    constructor
    · rintro ⟨p, hp, heq⟩
      obtain rfl := e.injective heq
      exact (mem_epigraph_univ_iff (f := h)).mp hp
    · intro hr
      exact ⟨(x, r), (mem_epigraph_univ_iff (f := h)).mpr hr, rfl⟩
  have translate (x d : Fin n → ℝ) (r t : ℝ) :
      e (x, r) + t • e (d, 0) = e (x + t • d, r) := by
    rw [← e.map_smul, ← e.map_add]
    congr 1
    ext <;> simp
  have hcommon : recessionCone ℝ P ∩ recessionCone ℝ E ⊆ _root_.linealitySpace ℝ E := by
    rintro v ⟨hvP, hvE⟩
    obtain ⟨⟨d, s⟩, rfl⟩ := e.surjective v
    have hP₀ := mem_recessionCone_iff.mp hvP ((memP x₀ 0).mpr ⟨hx₀C, rfl⟩) 1 zero_le_one
    rw [one_smul, ← e.map_add] at hP₀
    have hs : s = 0 := by
      have hs := ((memP (x₀ + d) (0 + s)).mp hP₀).2
      simpa only [zero_add] using hs
    subst s
    have hdC : d ∈ Set.rayRecessionCone ℝ C := by
      apply Set.mem_rayRecessionCone_iff.mpr
      intro x hx t ht
      have hp := mem_recessionCone_iff.mp hvP ((memP x 0).mpr ⟨hx, rfl⟩) t ht
      rw [translate] at hp
      exact ((memP _ _).mp hp).1
    have hd : d ∈ recessionConeEReal h := by
      apply (mem_recessionConeEReal_iff h d).mpr
      intro x hx
      have hr : ((h x).toReal : EReal) = h x :=
        EReal.coe_toReal (ne_of_lt hx) (hproper.2.2 x (by simp))
      have he := mem_recessionCone_iff.mp hvE
        ((memE x (h x).toReal).mpr hr.ge) 1 zero_le_one
      rw [translate, one_smul] at he
      exact EReal.sub_nonpos.mpr (((memE _ _).mp he).trans hr.le)
    obtain ⟨a, ha⟩ := haffine d hd
    have haRay x hx t (_ht : 0 ≤ t) := ha x hx t
    have ha₀ : a = 0 := le_antisymm
      (affineSlope_nonpos_of_mem_recessionCone h hproper hd hx₀top haRay)
      (affineSlope_nonneg_of_mem_rayRecessionCone h hproper C hdC hx₀C hx₀top haRay hbounded)
    apply _root_.mem_linealitySpace_iff.mpr
    rintro z hz t
    obtain ⟨⟨x, r⟩, rfl⟩ := e.surjective z
    have hxr := (memE x r).mp hz
    have hx : x ∈ _root_.effectiveDomain Set.univ h := by
      rw [effectiveDomain_univ_eq_effective_domain]
      exact hxr.trans_lt (EReal.coe_lt_top r)
    rw [translate]
    apply (memE _ _).mpr
    rw [ha x hx t, ha₀]
    simpa using hxr
  have hP : is_polyhedron P :=
    (isPolyhedralConvexSet_iff_is_polyhedron P).mp (hCpoly.linear_image j)
  have hEconv : Convex ℝ E := by
    have hepi : Convex ℝ (epigraph Set.univ h) := hclosed.1
    exact hepi.linear_image e.toLinearMap
  have hEclosed : IsClosed E :=
    e.toContinuousLinearEquiv.toHomeomorph.isClosed_image.mpr
      (isClosed_epigraph_univ_of_lowerSemicontinuous hclosed.2)
  have hdiff := hP.isClosed_sub hEconv hEclosed hcommon
  have hH : H = (fun r : ℝ => e (0, -r)) ⁻¹' (P - E) := by
    ext r
    change (∃ x ∈ C, h x ≤ (r : EReal)) ↔ e (0, -r) ∈ P - E
    constructor
    · rintro ⟨x, hx, hr⟩
      exact Set.mem_sub.mpr ⟨e (x, 0), (memP x 0).mpr ⟨hx, rfl⟩,
        e (x, r), (memE x r).mpr hr, by rw [← map_sub e]; simp⟩
    · rintro (hr : e (0, -r) ∈ P - E)
      obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨⟨y, s⟩, hs, rfl⟩, heq⟩ := Set.mem_sub.mp hr
      change e (x, 0) - e (y, s) = e (0, -r) at heq
      rw [← map_sub e] at heq
      have hpair := e.injective heq
      have hxy : x = y := sub_eq_zero.mp (congrArg Prod.fst hpair)
      have hsr : s = r := by
        have hneg : -s = -r := by simpa using congrArg Prod.snd hpair
        exact neg_injective hneg
      subst y
      subst s
      exact ⟨x, hx, (mem_epigraph_univ_iff (f := h)).mp hs⟩
  rw [hH]
  exact hdiff.preimage
    (e.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_const.prodMk continuous_id.neg))

/-- A polyhedral or finitely generated convex extended-real objective with a real lower
bound on a nonempty polyhedral feasible set attains its infimum there. -/
theorem exists_min_on_polyhedral_of_polyhedral_or_fg
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hpoly_or_fg : IsPolyhedralConvexFunction n h ∨ IsFinitelyGeneratedConvexFunction n h)
    (C : Set (Fin n → ℝ))
    (hCpoly : IsPolyhedralConvexSet n C) (hbounded : HasRealLowerBoundOn h C) :
    Set.Nonempty C → ∃ x : C, h x = ⨅ y : C, h y := by
  intro hCne
  apply exists_min_of_closed_feasible_heights h C hCne hbounded
  have hpoly := hpoly_or_fg.elim id IsFinitelyGeneratedConvexFunction.isPolyhedral
  let e := prodLinearEquiv_append_coord n
  let proj := (LinearMap.fst ℝ (Fin n → ℝ) ℝ).comp e.symm.toLinearMap
  let P := (e '' epigraph Set.univ h) ∩ proj ⁻¹' C
  let height : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    (LinearMap.pi fun _ : Fin 1 => LinearMap.id).comp
      ((LinearMap.snd ℝ (Fin n → ℝ) ℝ).comp e.symm.toLinearMap)
  have hEpoly : IsPolyhedralConvexSet (n + 1) (e '' epigraph Set.univ h) := by
    change IsPolyhedralConvexSet _ ((fun p => (prodLinearEquiv_append (n := n) p).ofLp) '' _)
    exact hpoly.2
  have hPpoly : IsPolyhedralConvexSet _ P := hEpoly.inter (hCpoly.linear_preimage proj)
  have hH : {r : ℝ | ∃ x ∈ C, h x ≤ (r : EReal)} =
      (fun r : ℝ => fun _ : Fin 1 => r) ⁻¹' (height '' P) := by
    ext r
    change (∃ x ∈ C, h x ≤ (r : EReal)) ↔ (fun _ : Fin 1 => r) ∈ height '' P
    have hproj (x : Fin n → ℝ) (s : ℝ) : proj (e (x, s)) = x := by
      simp [proj]
    have hheight (x : Fin n → ℝ) (s : ℝ) (i : Fin 1) : height (e (x, s)) i = s := by
      simp [height]
    constructor
    · rintro ⟨x, hx, hr⟩
      refine ⟨e (x, r), ⟨⟨(x, r), (mem_epigraph_univ_iff (f := h)).mpr hr, rfl⟩, ?_⟩, ?_⟩
      · change proj (e (x, r)) ∈ C
        rwa [hproj]
      · funext i
        exact hheight x r i
    · rintro ⟨z, ⟨⟨⟨x, s⟩, he, rfl⟩, hz⟩, hh⟩
      have hx : x ∈ C := by
        change proj (e (x, s)) ∈ C at hz
        rwa [hproj] at hz
      have hs : s = r := (hheight x s 0).symm.trans (congrFun hh 0)
      subst s
      exact ⟨x, hx, (mem_epigraph_univ_iff (f := h)).mp he⟩
  rw [hH]
  exact (hPpoly.linear_image height).closed_finite_faces.1.preimage
    (continuous_pi fun _ => continuous_id)

end ERealFunction
