/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Perspective.Closed
import ReasLib.Analysis.Convex.Perspective.Support
public import ReasLib.Analysis.Convex.Polar.Obverse
import ReasLib.Analysis.Convex.Conjugate.DomainSupport
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The obverse and the closed perspective

For a nonnegative closed convex function vanishing at the origin, the zero
sublevel of its obverse is the unit sublevel of its recession function.
The real-height epigraph of the obverse is the unit sublevel of the closed
perspective with the spatial coordinate first.

The scale-one and height-one slices of the closed perspective epigraph
recover the epigraphs of the original function and of the obverse,
respectively. The positive-height part is dense in the whole epigraph,
which is the least closed convex cone containing the height-one lift of
the obverse epigraph.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open ERealFunction
open scoped Matrix

/-- For a nonnegative closed convex function with `f 0 = 0`, the zero sublevel of its
obverse is the unit sublevel of its recession function. -/
lemma obverseConvex_le_zero_iff_recession_le_one {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0)
    (x : Fin n → ℝ) :
    obverseConvex f x ≤ (0 : EReal) ↔ recessionFunctionEReal f x ≤ (1 : EReal) := by
  classical
  let fStar : (Fin n → ℝ) → EReal := ERealConvex.fenchelConjugate f
  have hproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f :=
    properConvexFunctionOn_of_nonneg_closedConvex_zero (f := f) hf_nonneg hf_closed hf0
  have hpolar : obverseConvex f = polarConvex fStar := by
    funext y
    exact (polarFenchelConjugate_eq_sInf_dilation_le_one f hf_nonneg hf_closed hf0 y).symm
  have hA_nonneg : ∀ y, (0 : EReal) ≤ fStar y :=
    fenchelConjugate_nonneg_of_nonneg_zero f hf0
  have hnonneg_polar := polarConvex.nonneg fStar x
  have hdom_iff :
      recessionFunctionEReal f x ≤ (1 : EReal) ↔
        ∀ y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) fStar,
          (y ⬝ᵥ x : ℝ) ≤ (1 : ℝ) := by
    simpa only [fStar, EReal.coe_one, effectiveDomain_univ_eq_effective_domain,
      ERealConvex.support_domain_conjugate_eq_recession f hproper hf_closed] using
      (SupportFunction.coordinate_le_coe_iff (effective_domain (ERealConvex.fenchelConjugate f)) x 1)
  constructor
  · intro hle
    have hle' : polarConvex fStar x ≤ (0 : EReal) := by
      simpa [hpolar] using hle
    have hzero : polarConvex fStar x = (0 : EReal) :=
      le_antisymm hle' hnonneg_polar
    let hA : Set EReal :=
      {μStar : EReal |
        0 ≤ μStar ∧
          ∀ y : Fin n → ℝ,
            ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + μStar * fStar y}
    have hA_upper :
        ∀ {μ μ' : EReal}, μ ∈ hA → μ ≤ μ' → μ' ∈ hA := by
      intro μ μ' hμ hle
      refine ⟨le_trans hμ.1 hle, ?_⟩
      intro y
      have hineq := hμ.2 y
      have hmul :
          μ * fStar y ≤ μ' * fStar y :=
        mul_le_mul_of_nonneg_right hle (hA_nonneg y)
      have hsum : (1 : EReal) + μ * fStar y ≤ (1 : EReal) + μ' * fStar y := by
        simpa [add_comm, add_left_comm, add_assoc] using (add_le_add_left hmul (1 : EReal))
      exact le_trans hineq hsum
    have hforall_eps :
        ∀ ε : ℝ, 0 < ε →
          ∀ y : Fin n → ℝ,
            ((y ⬝ᵥ x : ℝ) : EReal) ≤
              (1 : EReal) + (ε : EReal) * fStar y := by
      intro ε hε y
      have hlt : (sInf hA) < (ε : EReal) := by
        have hε' : (0 : EReal) < (ε : EReal) := by exact_mod_cast hε
        have hzero' : sInf hA = (0 : EReal) := by
          simpa [polarConvex, hA] using hzero
        simpa [hzero'] using hε'
      have hmem : ∃ μ ∈ hA, μ < (ε : EReal) := by
        classical
        by_contra hcontra
        have hle' : (ε : EReal) ≤ sInf hA := by
          refine le_sInf ?_
          intro μ hμ
          by_contra hlt'
          have hlt'' : μ < (ε : EReal) := lt_of_not_ge hlt'
          exact hcontra ⟨μ, hμ, hlt''⟩
        exact (not_le_of_gt hlt) hle'
      rcases hmem with ⟨μ, hμA, hμlt⟩
      have hεA : (ε : EReal) ∈ hA :=
        hA_upper hμA (le_of_lt hμlt)
      exact hεA.2 y
    have hrec : ∀ y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) fStar,
        (y ⬝ᵥ x : ℝ) ≤ (1 : ℝ) := by
      intro y hy
      have hy_top : fStar y ≠ (⊤ : EReal) := by
        have hy_lt : fStar y < (⊤ : EReal) := by
          simpa [effectiveDomain_eq] using hy
        exact (lt_top_iff_ne_top).1 hy_lt
      have hy_bot : fStar y ≠ (⊥ : EReal) := by
        intro hbot
        have h0le' : (0 : EReal) ≤ (⊥ : EReal) := by
          simpa [hbot] using (hA_nonneg y)
        have hbotlt : (⊥ : EReal) < (0 : EReal) := by simp
        exact (not_le_of_gt hbotlt) h0le'
      set r : ℝ := (fStar y).toReal
      have hr_eq : (r : EReal) = fStar y := by
        exact (EReal.coe_toReal hy_top hy_bot)
      have hr_nonneg : 0 ≤ r := by
        have h0le : (0 : EReal) ≤ (r : EReal) := by
          simpa [hr_eq] using (hA_nonneg y)
        exact (EReal.coe_le_coe_iff).1 h0le
      have hreal_ineq :
          ∀ ε : ℝ, 0 < ε → (y ⬝ᵥ x : ℝ) ≤ 1 + ε * r := by
        intro ε hε
        have hineq := hforall_eps ε hε y
        have hineq' :
            ((y ⬝ᵥ x : ℝ) : EReal) ≤
              ((1 + ε * r : ℝ) : EReal) := by
          simpa [hr_eq, EReal.coe_add, EReal.coe_mul, add_comm, add_left_comm, add_assoc] using hineq
        exact (EReal.coe_le_coe_iff).1 hineq'
      have hle_one : (y ⬝ᵥ x : ℝ) ≤ (1 : ℝ) := by
        by_cases hr0 : r = 0
        · have hineq := hreal_ineq 1 (by linarith)
          simpa [hr0] using hineq
        · have hrpos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
          have hforall :
              ∀ δ : ℝ, 0 < δ → (y ⬝ᵥ x : ℝ) ≤ 1 + δ := by
            intro δ hδ
            have hεpos : 0 < δ / r := by exact div_pos hδ hrpos
            have hineq := hreal_ineq (δ / r) hεpos
            have hcalc : (δ / r) * r = δ := by
              field_simp [hr0]
            simpa [hcalc] using hineq
          exact le_of_forall_pos_le_add hforall
      exact hle_one
    exact (hdom_iff.mpr hrec)
  · intro hrec
    have hrec' : ∀ y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) fStar,
        (y ⬝ᵥ x : ℝ) ≤ (1 : ℝ) :=
      (hdom_iff.mp hrec)
    have hA :
        {μ : EReal |
            ∃ t : ℝ, 0 < t ∧ μ = (t : EReal)} ⊆
          {μStar : EReal |
            0 ≤ μStar ∧
              ∀ y : Fin n → ℝ,
                ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + μStar * fStar y} := by
      intro μ hμ
      rcases hμ with ⟨t, ht, rfl⟩
      refine ⟨by exact_mod_cast (le_of_lt ht), ?_⟩
      intro y
      by_cases hy : y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) fStar
      · have hy_le : (y ⬝ᵥ x : ℝ) ≤ (1 : ℝ) := hrec' y hy
        have hy_le' : ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) := by
          exact_mod_cast hy_le
        have hnonneg : (0 : EReal) ≤ (t : EReal) * fStar y := by
          have ht_nonneg : (0 : EReal) ≤ (t : EReal) := by exact_mod_cast (le_of_lt ht)
          have hf_nonneg' : (0 : EReal) ≤ fStar y := hA_nonneg y
          have hmul := mul_le_mul_of_nonneg_left hf_nonneg' ht_nonneg
          simpa using hmul
        have hsum : (1 : EReal) ≤ (1 : EReal) + (t : EReal) * fStar y := by
          simpa [add_comm, add_left_comm, add_assoc] using (add_le_add_left hnonneg (1 : EReal))
        exact le_trans hy_le' hsum
      · have hy_top : fStar y = (⊤ : EReal) := by
          by_contra hne
          have hlt : fStar y < (⊤ : EReal) := (lt_top_iff_ne_top).2 hne
          have hy_mem : y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) fStar := by
            have : y ∈ (Set.univ : Set (Fin n → ℝ)) ∧ fStar y < (⊤ : EReal) :=
              ⟨by simp, hlt⟩
            simpa [effectiveDomain_eq] using this
          exact hy hy_mem
        have htop :
            (1 : EReal) + (t : EReal) * fStar y = (⊤ : EReal) := by
          have hne : (1 : EReal) ≠ (⊥ : EReal) := by
            simpa using (EReal.coe_ne_bot (1 : ℝ))
          have htop' : (1 : EReal) + (⊤ : EReal) = (⊤ : EReal) := by
            simpa using (EReal.add_top_of_ne_bot (x := (1 : EReal)) hne)
          simpa [hy_top, EReal.coe_mul_top_of_pos ht] using htop'
        simp [htop]
    have hA_sInf : sInf
        {μStar : EReal |
            0 ≤ μStar ∧
              ∀ y : Fin n → ℝ,
                ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + μStar * fStar y} =
        (0 : EReal) := by
      have hle : sInf
          {μStar : EReal |
              0 ≤ μStar ∧
                ∀ y : Fin n → ℝ,
                  ((y ⬝ᵥ x : ℝ) : EReal) ≤ (1 : EReal) + μStar * fStar y} ≤ (0 : EReal) := by
        have hS :
            sInf
                {μ : EReal | ∃ t : ℝ, 0 < t ∧ μ = (t : EReal)} = (0 : EReal) :=
          sInf_pos_real_eq_zero
        have hsubset :
            {μ : EReal | ∃ t : ℝ, 0 < t ∧ μ = (t : EReal)} ⊆
                {μStar : EReal |
                    0 ≤ μStar ∧
                      ∀ y : Fin n → ℝ,
                        ((y ⬝ᵥ x : ℝ) : EReal) ≤
                          (1 : EReal) + μStar * fStar y} := hA
        have hle' :
            sInf
                {μStar : EReal |
                    0 ≤ μStar ∧
                      ∀ y : Fin n → ℝ,
                        ((y ⬝ᵥ x : ℝ) : EReal) ≤
                          (1 : EReal) + μStar * fStar y} ≤
              sInf {μ : EReal | ∃ t : ℝ, 0 < t ∧ μ = (t : EReal)} :=
          sInf_le_sInf hsubset
        simpa [hS] using hle'
      exact le_antisymm hle hnonneg_polar
    have hpol : polarConvex fStar x = (0 : EReal) := by
      unfold polarConvex
      simpa using hA_sInf
    simp [hpolar, hpol]
/-- For nonnegative closed convex `f` with `f 0 = 0`, the real-height epigraph of its
obverse is the unit sublevel of its closed perspective, with vector coordinate first. -/
theorem realEpigraph_obverseConvex_eq_perspective_sublevel {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0) :
    realEpigraph (obverseConvex f) =
      realSublevelSet (fun p : (Fin n → ℝ) × ℝ ↦ closedPerspectiveOfEReal f (p.2, p.1)) 1 := by
  ext p
  rcases p with ⟨x, lam⟩
  rw [mem_realEpigraph, mem_realSublevelSet, EReal.coe_one]
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · rw [closedPerspectiveOfEReal_apply_of_neg _ hneg]
    have hneg' : (lam : EReal) < (0 : EReal) := by exact_mod_cast hneg
    have hlt := hneg'.trans_le (obverseConvex_nonneg f x)
    exact iff_of_false hlt.not_ge (by simpa only [EReal.coe_one] using not_top_le_coe (1 : ℝ))
  · rw [EReal.coe_zero, closedPerspectiveOfEReal_apply_zero]
    exact obverseConvex_le_zero_iff_recession_le_one f hf_nonneg hf_closed hf0 x
  · rw [closedPerspectiveOfEReal_apply_of_pos _ hpos]
    exact obverseConvex_le_coe_pos_iff_perspective_le_one f hf_nonneg hf_closed hf0 hpos

/-- For nonnegative closed convex `f` with `f 0 = 0`, projecting the scale-one slice of the
closed perspective epigraph gives the epigraph of `f`, and projecting its height-one
slice gives the epigraph of the obverse. -/
theorem obverseConvex_closedPerspective_slices {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0) :
    let P := realEpigraph (closedPerspectiveOfEReal f)
    (fun q : (ℝ × (Fin n → ℝ)) × ℝ ↦ (q.1.2, q.2)) ''
        (P ∩ {q | q.1.1 = (1 : ℝ)}) = realEpigraph f ∧
    (fun q : (ℝ × (Fin n → ℝ)) × ℝ ↦ (q.1.2, q.1.1)) ''
        (P ∩ {q | q.2 = (1 : ℝ)}) = realEpigraph (obverseConvex f) :=
  ⟨image_closedPerspective_scale_one f, (image_closedPerspective_height_one f).trans
    (realEpigraph_obverseConvex_eq_perspective_sublevel f hf_nonneg hf_closed hf0).symm⟩

namespace ERealConvex

/-- The real-height epigraph of the closed perspective of a nonnegative closed convex
function `f` with `f 0 = 0` is contained in every closed convex cone containing the
height-one lift of the real epigraph of the obverse of `f`. -/
theorem realEpigraph_closedPerspective_subset_closedCone {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0) :
    ∀ K : ConvexCone ℝ ((ℝ × (Fin n → ℝ)) × ℝ),
      IsClosed (K : Set ((ℝ × (Fin n → ℝ)) × ℝ)) →
        (∀ (lam : ℝ) (x : Fin n → ℝ),
          obverseConvex f x ≤ (lam : EReal) → ((lam, x), (1 : ℝ)) ∈ K) →
        realEpigraph (closedPerspectiveOfEReal f) ⊆ (K : Set ((ℝ × (Fin n → ℝ)) × ℝ)) := by
  intro K hKclosed hK
  rw [realEpigraph_closedPerspective_eq_closure_inter_height_pos hf_nonneg hf_closed hf0]
  apply closure_minimal _ hKclosed
  rintro ⟨⟨lam, x⟩, μ⟩ ⟨hq, hμ⟩
  change 0 < μ at hμ
  have hle := closedPerspective_div_le_one hf_nonneg hf_closed hf0 hμ (mem_realEpigraph.mp hq)
  have hmem : (μ⁻¹ • x, lam / μ) ∈ realEpigraph (obverseConvex f) := by
    rw [realEpigraph_obverseConvex_eq_perspective_sublevel f hf_nonneg hf_closed hf0,
      mem_realSublevelSet, EReal.coe_one]
    exact hle
  have hscaled := K.smul_mem hμ (hK _ _ (mem_realEpigraph.mp hmem))
  have hscale : μ • ((lam / μ, μ⁻¹ • x), (1 : ℝ)) = ((lam, x), μ) := by
    have hfirst : μ * (lam / μ) = lam := by field_simp [hμ.ne']
    simp [Prod.smul_mk, smul_eq_mul, hfirst, smul_smul, hμ.ne']
  exact hscale ▸ hscaled

/-- For nonnegative closed convex `f` with `f 0 = 0`, the real-height epigraph of its
closed perspective is the closure of its positive-height slice and is contained in
every closed convex cone containing the height-one lift of the epigraph of its obverse.
In the obverse epigraph description, the scale and height coordinates exchange roles. -/
theorem closedPerspective_epigraph_density_and_least_obverse_cone {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0) :
    let P := realEpigraph (closedPerspectiveOfEReal f)
    P = closure (P ∩ {q | 0 < q.2}) ∧
      (∀ K : ConvexCone ℝ ((ℝ × (Fin n → ℝ)) × ℝ),
        IsClosed (K : Set ((ℝ × (Fin n → ℝ)) × ℝ)) →
          (∀ (lam : ℝ) (x : Fin n → ℝ),
            obverseConvex f x ≤ (lam : EReal) → ((lam, x), (1 : ℝ)) ∈ K) →
          P ⊆ (K : Set ((ℝ × (Fin n → ℝ)) × ℝ))) :=
  ⟨realEpigraph_closedPerspective_eq_closure_inter_height_pos hf_nonneg hf_closed hf0,
    realEpigraph_closedPerspective_subset_closedCone hf_nonneg hf_closed hf0⟩

end ERealConvex
