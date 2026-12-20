/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Duality.FenchelKuhnTucker
public import ReasLib.Optimization.Duality.FenchelAttainment
public import ReasLib.Optimization.Duality.FenchelRockafellar
public import ReasLib.Analysis.Convex.Conjugate.Orthant
public import ReasLib.Analysis.Convex.Polyhedral.LinearMap
import ReasLib.Analysis.Convex.Polyhedral.Function.Conjugate
import ReasLib.Analysis.Convex.Polyhedral.Function.Indicator
public import ReasLib.Data.EReal.Supremum

/-!
# Fenchel duality over a convex cone

For a closed proper convex function on a finite-dimensional real coordinate
space and a nonempty closed convex cone, the primal problem minimizes the
function over the cone. The dual infimum minimizes its Fenchel conjugate over
the positive dual cone. Primal or dual relative-interior qualifications give
equality of the primal infimum with the negative of the dual infimum and
attainment on the opposite side. For polyhedral cones the qualifications use
the whole cone or dual cone in place of its relative interior.

Feasible primal and dual points attain equality exactly when the dual vector
is a subgradient at the primal point and their dot product is zero. The
nonnegative orthant is polyhedral and is its own positive dual.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 31.
-/

@[expose] public section

open scoped Pointwise Matrix

namespace ERealConvex

/-- The positive coordinate dual of `K` is the set of vectors pairing nonnegatively with `K`. -/
noncomputable def coneDualFeasibleSet {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ↑(PointedCone.dual (dotProductBilin ℝ ℝ) (K : Set (Fin n → ℝ)))

/-- A vector belongs to the positive dual of `K` exactly when its dot product with every
point of `K` is nonnegative. -/
theorem mem_coneDualFeasibleSet_iff {n : ℕ} {K : ConvexCone ℝ (Fin n → ℝ)}
    {p : Fin n → ℝ} :
    p ∈ coneDualFeasibleSet K ↔ ∀ x ∈ (K : Set (Fin n → ℝ)), 0 ≤ dotProduct x p := by
  change p ∈ PointedCone.dual (dotProductBilin ℝ ℝ) (K : Set (Fin n → ℝ)) ↔ _
  constructor
  · intro hp x hx
    simpa only [dotProductBilin_apply_apply] using PointedCone.mem_dual.mp hp hx
  · intro hp
    apply PointedCone.mem_dual.mpr
    intro x hx
    simpa only [dotProductBilin_apply_apply] using hp x hx

private theorem neg_mem_polar_iff_mem_coneDualFeasibleSet {n : ℕ}
    {K : ConvexCone ℝ (Fin n → ℝ)} {p : Fin n → ℝ} :
    -p ∈ PointedCone.dual (-dotProductBilin ℝ ℝ) (K : Set (Fin n → ℝ)) ↔
      p ∈ coneDualFeasibleSet K := by
  rw [PointedCone.mem_negDotProduct_dual_iff, mem_coneDualFeasibleSet_iff]
  simp [dotProduct_neg]

/-- The primal infimum of `f` over the cone `K`, written as the infimum of `f + δ_K`. -/
noncomputable def conePrimalInfimum {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (K : ConvexCone ℝ (Fin n → ℝ)) : EReal :=
  ⨅ x, f x + extendedIndicator (K : Set (Fin n → ℝ)) x

/-- The dual infimum of `f⋆` over the cone-dual feasible set `K⋆`, written as the infimum of
`f⋆ + δ_{K⋆}`. -/
noncomputable def coneDualInfimum {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (K : ConvexCone ℝ (Fin n → ℝ)) : EReal :=
  ⨅ xStar, fenchelConjugate f xStar + extendedIndicator (coneDualFeasibleSet K) xStar

/-- Primal relative-interior qualification for cone-constrained Fenchel duality:
`ri (dom f) ∩ ri K ≠ ∅`. -/
def ConeConstraintQualificationA {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (K : ConvexCone ℝ (Fin n → ℝ)) : Prop :=
  Set.Nonempty
    (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
      euclideanRelativeInterior_fin n (K : Set (Fin n → ℝ)))

/-- Dual relative-interior qualification for cone-constrained Fenchel duality:
`ri (dom f⋆) ∩ ri K⋆ ≠ ∅`. -/
def ConeConstraintQualificationB {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (K : ConvexCone ℝ (Fin n → ℝ)) : Prop :=
  Set.Nonempty
    (euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f)) ∩
      euclideanRelativeInterior_fin n (coneDualFeasibleSet K))

/-- A convex cone is polyhedral here when its indicator function is a polyhedral convex
function. -/
def IsPolyhedralConstraintCone {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ)) : Prop :=
  IsPolyhedralConvexFunction n (extendedIndicator (K : Set (Fin n → ℝ)))

/-- The primal polyhedral qualification asks that the relative interior of the effective domain
of `f` meet the cone `K`. -/
def ConeConstraintQualificationAWithPolyhedralCone {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (K : ConvexCone ℝ (Fin n → ℝ)) : Prop :=
  Set.Nonempty
    (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) ∩
      (K : Set (Fin n → ℝ)))

/-- The dual polyhedral qualification asks that the relative interior of the effective domain
of the conjugate of `f` meet the positive dual cone. -/
def ConeConstraintQualificationBWithPolyhedralCone {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (K : ConvexCone ℝ (Fin n → ℝ)) : Prop :=
  Set.Nonempty
    (euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f)) ∩
      coneDualFeasibleSet K)

/-- The conjugate of the extended indicator of a nonempty closed convex cone at `-p` is
the extended indicator of its positive dual at `p`. -/
lemma fenchelConjugate_indicator_cone_neg
    {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ))
    (hK_closed : ERealFunction.ClosedConvexFunction (extendedIndicator (K : Set (Fin n → ℝ))))
    {x0 : Fin n → ℝ} (hx0K : x0 ∈ (K : Set (Fin n → ℝ))) :
    ∀ xStar : Fin n → ℝ,
      fenchelConjugate (extendedIndicator (K : Set (Fin n → ℝ))) (-xStar) =
        extendedIndicator (coneDualFeasibleSet K) xStar := by
  intro xStar
  rw [fenchelConjugate_extendedIndicator_eq_coordinate,
    SupportFunction.coordinate_convexCone_eq_polarIndicator K ⟨x0, hx0K⟩]
  by_cases hp : xStar ∈ coneDualFeasibleSet K
  · rw [extendedIndicator_of_mem hp,
      extendedIndicator_of_mem (neg_mem_polar_iff_mem_coneDualFeasibleSet.mpr hp)]
  · rw [extendedIndicator_of_not_mem hp,
      extendedIndicator_of_not_mem (fun h => hp (neg_mem_polar_iff_mem_coneDualFeasibleSet.mp h))]

private theorem indicator_primalObjective {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) (C : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    fenchelPrimalObjective f (fun y => -extendedIndicator C y) x =
      f x + extendedIndicator C x := by
  classical
  have hdom : effectiveDomain Set.univ (fun y => - -extendedIndicator C y) = C := by
    simp [effectiveDomain_univ_eq_effective_domain]
  unfold fenchelPrimalObjective
  rw [hdom]
  by_cases hx : x ∈ C
  · by_cases hfx : f x = ⊤
    · simp [effectiveDomain_eq, hx, hfx]
    · have hfdom : x ∈ effectiveDomain Set.univ f := by
        simp [effectiveDomain_eq, lt_top_iff_ne_top, hfx]
      simp [hx, hfdom, sub_eq_add_neg]
  · simp [hx, EReal.add_top_of_ne_bot (hf.2.2 x (Set.mem_univ x))]

private theorem exists_mem_of_attains_indicator_infimum {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ∀ x, f x ≠ ⊥) {C : Set (Fin n → ℝ)}
    (hC : C.Nonempty) {x : Fin n → ℝ}
    (hx : (⨅ y, f y + extendedIndicator C y) = f x + extendedIndicator C x) :
    ∃ y ∈ C, (⨅ z, f z + extendedIndicator C z) = f y := by
  classical
  by_cases hmem : x ∈ C
  · exact ⟨x, hmem, by simpa [extendedIndicator_of_mem hmem] using hx⟩
  · obtain ⟨y, hy⟩ := hC
    have htop : (⨅ z, f z + extendedIndicator C z) = (⊤ : EReal) := by
      simpa [extendedIndicator_of_not_mem hmem, EReal.add_top_of_ne_bot (hf x)] using hx
    have hle := iInf_le (fun z => f z + extendedIndicator C z) y
    rw [htop, extendedIndicator_of_mem hy, add_zero] at hle
    exact ⟨y, hy, htop.trans (top_unique hle).symm⟩

/-- For a closed proper convex function on a finite coordinate space and a nonempty closed
convex cone, each relative-interior qualification gives equality of the primal infimum and
the negated dual infimum, with dual attainment under the primal qualification and primal
attainment under the dual qualification. If the cone is polyhedral, the corresponding
qualifications use the whole cone or dual cone. Feasible primal and dual points attain those
values with equality exactly when they satisfy the subgradient and complementarity conditions. -/
theorem cone_fenchel_duality {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (K : ConvexCone ℝ (Fin n → ℝ))
    (hK_nonempty : Set.Nonempty (K : Set (Fin n → ℝ)))
    (hK_closed : IsClosed (K : Set (Fin n → ℝ))) :
    let primal := conePrimalInfimum f K
    let dual := coneDualInfimum (n := n) f K
    (ConeConstraintQualificationA (n := n) f K →
      primal = -dual ∧
        ∃ xStar : Fin n → ℝ, xStar ∈ coneDualFeasibleSet K ∧ dual = fenchelConjugate f xStar) ∧
    (ConeConstraintQualificationB (n := n) f K →
      primal = -dual ∧
        ∃ x : Fin n → ℝ, x ∈ (K : Set (Fin n → ℝ)) ∧ primal = f x) ∧
    (IsPolyhedralConstraintCone (n := n) K →
      (ConeConstraintQualificationAWithPolyhedralCone (n := n) f K →
        primal = -dual ∧
          ∃ xStar : Fin n → ℝ,
            xStar ∈ coneDualFeasibleSet K ∧ dual = fenchelConjugate f xStar) ∧
      (ConeConstraintQualificationBWithPolyhedralCone (n := n) f K →
        primal = -dual ∧
          ∃ x : Fin n → ℝ, x ∈ (K : Set (Fin n → ℝ)) ∧ primal = f x)) ∧
    (∀ x xStar : Fin n → ℝ,
      (x ∈ (K : Set (Fin n → ℝ)) ∧
        xStar ∈ coneDualFeasibleSet K ∧
        f x = primal ∧
        primal = -dual ∧
        dual = fenchelConjugate f xStar) ↔
          dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x ∧
            x ∈ (K : Set (Fin n → ℝ)) ∧
            xStar ∈ coneDualFeasibleSet K ∧
            dotProduct x xStar = 0) := by
  classical
  dsimp only
  let C : Set (Fin n → ℝ) := K
  let D := coneDualFeasibleSet K
  let g : (Fin n → ℝ) → EReal := fun x => -extendedIndicator C x
  let gStar : (Fin n → ℝ) → EReal := fun p => -extendedIndicator D p
  let fStar := fenchelConjugate f
  have hzeroD : (0 : Fin n → ℝ) ∈ D := mem_coneDualFeasibleSet_iff.mpr (by simp)
  have hDne : D.Nonempty := ⟨0, hzeroD⟩
  have hDconv : Convex ℝ D := (PointedCone.dual (dotProductBilin ℝ ℝ) C).convex
  have hIndProper := properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty
    K.convex hK_nonempty
  have hIndClosed := ERealFunction.closedConvexFunction_extendedIndicator hK_closed K.convex
  have hg : ProperConvexFunctionOn Set.univ (fun x => -g x) := by
    simpa [g, C] using hIndProper
  have hg_closed : ClosedConcaveFunction g := by
    simpa [ClosedConcaveFunction, g, C] using hIndClosed
  have hfStar : ProperConvexFunctionOn Set.univ fStar := proper_fenchelConjugate_of_proper n hf
  have hgStar : ProperConvexFunctionOn Set.univ (fun p => -gStar p) := by
    simpa [gStar] using
      properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty hDconv hDne
  obtain ⟨x0, hx0K⟩ := hK_nonempty
  have hIndConj (p : Fin n → ℝ) :
      fenchelConjugate (extendedIndicator C) (-p) = extendedIndicator D p :=
    fenchelConjugate_indicator_cone_neg K hIndClosed hx0K p
  have hconj : concaveConjugate g = gStar := by
    funext p
    simpa [concaveConjugate_eq_neg_fenchelConjugate, g, gStar] using
      congrArg Neg.neg (hIndConj p)
  have hrawObj (x : Fin n → ℝ) : f x - g x = f x + extendedIndicator C x := by
    simp [g, sub_eq_add_neg]
  have hprimal (x : Fin n → ℝ) :
      fenchelPrimalObjective f g x = f x + extendedIndicator C x :=
    indicator_primalObjective f hf C x
  have hdualObj (p : Fin n → ℝ) :
      fenchelDualObjective f g p = -(fStar p + extendedIndicator D p) := by
    rw [fenchelDualObjective, hconj]
    change -extendedIndicator D p - fStar p = -(fStar p + extendedIndicator D p)
    have hδ : extendedIndicator D p ≠ (⊥ : EReal) := by
      by_cases hp : p ∈ D <;> simp [hp]
    simpa only [sub_eq_add_neg, add_comm] using
      (EReal.neg_add (Or.inl (hfStar.2.2 p (by simp))) (Or.inr hδ)).symm
  have hdual : (⨆ p, fenchelDualObjective f g p) = -coneDualInfimum f K := by
    simp only [hdualObj, ereal_iSup_neg_eq_neg_iInf, coneDualInfimum, fStar, D]
  have hprimalVal : (⨅ x, fenchelPrimalObjective f g x) = conePrimalInfimum f K := by
    simp only [hprimal, conePrimalInfimum, C]
  have hPrimalAttainment {x : Fin n → ℝ}
      (hx : conePrimalInfimum f K = f x + extendedIndicator C x) :
      ∃ y ∈ (K : Set (Fin n → ℝ)), conePrimalInfimum f K = f y :=
    exists_mem_of_attains_indicator_infimum f (fun y => hf.2.2 y (by simp)) ⟨x0, hx0K⟩ hx
  have hDualAttainment {p : Fin n → ℝ}
      (hp : -coneDualInfimum f K = fenchelDualObjective f g p) :
      ∃ y ∈ coneDualFeasibleSet K, coneDualInfimum f K = fenchelConjugate f y := by
    rw [hdualObj] at hp
    exact exists_mem_of_attains_indicator_infimum fStar (fun y => hfStar.2.2 y (by simp))
      hDne (neg_injective hp)
  have hdomC : effectiveDomain Set.univ (fun x => -g x) = C := by
    simp [g, effectiveDomain_univ_eq_effective_domain]
  have hdomD : effectiveDomain Set.univ (fun p => -concaveConjugate g p) = D := by
    have hneg : (fun p => -concaveConjugate g p) = extendedIndicator D := by
      funext p
      rw [hconj]
      simp [gStar]
    rw [hneg, effectiveDomain_univ_eq_effective_domain, effective_domain_extendedIndicator]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hA
    have hqual : (intrinsicInterior ℝ (effective_domain f) ∩
        intrinsicInterior ℝ (effective_domain (extendedIndicator C))).Nonempty := by
      simpa only [ConeConstraintQualificationA, euclideanRelativeInterior_fin_eq_intrinsicInterior,
        effectiveDomain_univ_eq_effective_domain, effective_domain_extendedIndicator] using hA
    have hproper {F : (Fin n → ℝ) → EReal} (hF : ProperConvexFunctionOn Set.univ F) :
        IsProperExtendedRealFunction F := by
      refine ⟨fun x => hF.2.2 x (by simp), ?_⟩
      rw [← effectiveDomain_univ_eq_effective_domain]
      exact properConvexFunctionOn_effectiveDomain_nonempty hF
    have hfconv := (convexFunctionOn_univ_iff_is_convex_function f).mp hf.1
    have hI := (convexFunctionOn_univ_iff_is_convex_function _).mp hIndProper.1
    have hobj (p : Fin n → ℝ) :
        fenchel_dual_objective f (extendedIndicator C) (dotProductEquiv ℝ (Fin n) p) =
          fenchelDualObjective f g p := by
      rw [fenchel_dual_objective_apply, ← map_neg (dotProductEquiv ℝ (Fin n)),
        ← fenchelConjugate_eq_conjugate_function f p,
        ← fenchelConjugate_eq_conjugate_function (extendedIndicator C) (-p), hIndConj, hdualObj]
      change -fStar p - extendedIndicator D p = -(fStar p + extendedIndicator D p)
      have hδ : extendedIndicator D p ≠ (⊥ : EReal) := by
        by_cases hp : p ∈ D <;> simp [hp]
      exact (EReal.neg_add (Or.inl (hfStar.2.2 p (by simp))) (Or.inr hδ)).symm
    have hsup : fenchel_dual_problem_value f (extendedIndicator C) =
        (⨆ p, fenchelDualObjective f g p) := by
      rw [fenchel_dual_problem_value_eq_sSup, sSup_range]
      exact ((dotProductEquiv ℝ (Fin n)).iSup_congr (fun p => hobj p)).symm
    have heq := fenchel_duality_value_eq f (extendedIndicator C) (hproper hf)
      (hproper hIndProper) hfconv hI hqual
    obtain ⟨q, hq⟩ := exists_isGreatest_fenchel_dual_objective f (extendedIndicator C)
      (hproper hf) (hproper hIndProper) hfconv hI hqual
    obtain ⟨p, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective q
    have hp : (⨆ r, fenchelDualObjective f g r) = fenchelDualObjective f g p := by
      rw [← hsup, fenchel_dual_problem_value_eq_sSup, hq.isLUB.sSup_eq, hobj]
    exact ⟨by simpa only [conePrimalInfimum, ← hsup, ← hdual, sInf_range] using heq,
      hDualAttainment (hdual.symm.trans hp)⟩
  · intro hB
    have hri : (euclideanRelativeInterior_fin n
        (effectiveDomain Set.univ (fun p => -concaveConjugate g p)) ∩
        euclideanRelativeInterior_fin n (effectiveDomain Set.univ fStar)).Nonempty := by
      rw [hdomD, Set.inter_comm]
      exact hB
    obtain ⟨heq, x, hx⟩ :=
      fenchel_duality_primal_attained_of_conjugate_ri f g hf hg hf_closed hg_closed hri
    exact ⟨hprimalVal.symm.trans (heq.trans hdual),
      hPrimalAttainment (hprimalVal.symm.trans (hx.trans (hprimal x)))⟩
  · intro hpoly
    have hCpoly : IsPolyhedralConvexFunction n (extendedIndicator C) := hpoly
    constructor
    · intro hA
      have hri : (euclideanRelativeInterior_fin n (effectiveDomain Set.univ f) ∩
          effectiveDomain Set.univ (fun x => -g x)).Nonempty := by
        rw [hdomC]
        exact hA
      obtain ⟨heq, p, hp⟩ := (fenchel_duality_dual_attained_of_polyhedral f g hf hg).1
        ⟨⟨by simpa [g] using hCpoly, fun x => hg.2.2 x (by simp)⟩, hri⟩
      exact ⟨hprimalVal.symm.trans (heq.trans hdual), hDualAttainment (hdual.symm.trans hp)⟩
    · intro hB
      have hCconj : fenchelConjugate (extendedIndicator C) = extendedIndicator (-D) := by
        funext p
        simpa only [neg_neg] using
          (hIndConj (-p)).trans (by
            by_cases hp : -p ∈ D
            · rw [extendedIndicator_of_mem hp, extendedIndicator_of_mem (Set.mem_neg.mpr hp)]
            · rw [extendedIndicator_of_not_mem hp,
                extendedIndicator_of_not_mem (fun h => hp (Set.mem_neg.mp h))])
      have hDpoly : IsPolyhedralConvexFunction n (extendedIndicator D) := by
        have hpolyConj := polyhedralConvexFunction_fenchelConjugate n (extendedIndicator C) hCpoly
        rw [hCconj] at hpolyConj
        simpa using (IsPolyhedralConvexFunction.of_extendedIndicator hpolyConj).neg.extendedIndicator
      have hri : (euclideanRelativeInterior_fin n (effectiveDomain Set.univ fStar) ∩
          effectiveDomain Set.univ (fun p => -gStar p)).Nonempty := by
        have hd : effectiveDomain Set.univ (fun p => -gStar p) = D := by
          simp [gStar, effectiveDomain_univ_eq_effective_domain]
        rw [hd]
        exact hB
      obtain ⟨heq, x, hx⟩ := (fenchel_duality_dual_attained_of_polyhedral
        fStar gStar hfStar hgStar).1
          ⟨⟨by simpa [gStar] using hDpoly, fun p => hgStar.2.2 p (by simp)⟩, hri⟩
      have hfBiconj : fenchelConjugate fStar = f :=
        fenchelConjugate_biconjugate_eq_of_closedConvex n f hf_closed.2 hf_closed.1
          (fun y => hf.2.2 y (by simp))
      have hIBiconj : fenchelConjugate (fenchelConjugate (extendedIndicator C)) =
          extendedIndicator C :=
        fenchelConjugate_biconjugate_eq_of_closedConvex n _ hIndClosed.2 hIndClosed.1
          (fun y => hIndProper.2.2 y (by simp))
      have hgBiconj (y : Fin n → ℝ) : concaveConjugate gStar y = g y := by
        rw [concaveConjugate_eq_neg_fenchelConjugate]
        have hgStarNeg : (fun p => -gStar p) =
            fun p => fenchelConjugate (extendedIndicator C) (-p) := by
          funext p
          simp [gStar, hIndConj]
        rw [hgStarNeg, fenchelConjugate_comp_neg, neg_neg, hIBiconj]
      have hobj (y : Fin n → ℝ) :
          fenchelDualObjective fStar gStar y = -(f y + extendedIndicator C y) := by
        rw [fenchelDualObjective, hgBiconj, hfBiconj]
        change -extendedIndicator C y - f y = -(f y + extendedIndicator C y)
        simpa only [sub_eq_add_neg, add_comm] using
          (EReal.neg_add (Or.inl (hf.2.2 y (by simp)))
            (Or.inr (hIndProper.2.2 y (by simp)))).symm
      simp only [indicator_primalObjective fStar hfStar D, gStar, hobj,
        ereal_iSup_neg_eq_neg_iInf] at heq hx
      change coneDualInfimum f K = -conePrimalInfimum f K at heq
      change -conePrimalInfimum f K = -(f x + extendedIndicator C x) at hx
      exact ⟨by simpa using (congrArg Neg.neg heq).symm,
        hPrimalAttainment (neg_injective hx)⟩
  · intro x xStar
    have hrawInf : (⨅ z, f z - g z) = conePrimalInfimum f K := by
      simp only [hrawObj, conePrimalInfimum, C]
    have hrawDualObj (p : Fin n → ℝ) :
        concaveConjugate g p - fenchelConjugate f p =
          -(fenchelConjugate f p + extendedIndicator (coneDualFeasibleSet K) p) :=
      hdualObj p
    have hrawSup :
        (⨆ p, concaveConjugate g p - fenchelConjugate f p) = -coneDualInfimum f K :=
      hdual
    have hsuper (hxK : x ∈ (K : Set (Fin n → ℝ))) : dotProductEquiv ℝ (Fin n) x ∈
        ERealFunction.superdifferentialAt (concaveConjugate g) xStar ↔
        xStar ∈ coneDualFeasibleSet K ∧ dotProduct x xStar = 0 := by
      rw [hconj]
      change ERealFunction.IsSupergradientAt gStar xStar (dotProductEquiv ℝ (Fin n) x) ↔ _
      constructor
      · intro hs
        have hAtZero := hs (0 : Fin n → ℝ)
        by_cases hp : xStar ∈ D
        · have hE : (0 : EReal) ≤ ((dotProduct x (-xStar) : ℝ) : EReal) := by
            simpa [gStar, extendedIndicator_of_mem hzeroD, extendedIndicator_of_mem hp,
              dotProductEquiv_apply_apply] using hAtZero
          have hreal : 0 ≤ dotProduct x (-xStar) := by exact_mod_cast hE
          exact ⟨hp, le_antisymm (by simpa using hreal)
            (mem_coneDualFeasibleSet_iff.mp hp x hxK)⟩
        · simp [gStar, extendedIndicator_of_mem hzeroD, extendedIndicator_of_not_mem hp,
            dotProductEquiv_apply_apply] at hAtZero
      · rintro ⟨hp, hcomp⟩ z
        have hpD : xStar ∈ D := hp
        by_cases hz : z ∈ D
        · have hreal : 0 ≤ dotProduct x (z - xStar) := by
            rw [dotProduct_sub, hcomp, sub_zero]
            exact mem_coneDualFeasibleSet_iff.mp hz x hxK
          have hE : (0 : EReal) ≤ ((dotProduct x (z - xStar) : ℝ) : EReal) := by
            exact_mod_cast hreal
          simpa [gStar, extendedIndicator_of_mem hz, extendedIndicator_of_mem hpD,
            dotProductEquiv_apply_apply] using hE
        · simp [gStar, extendedIndicator_of_not_mem hz]
    have hOpt :=
      fenchelComposite_optimality_iff_kuhnTucker
        (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) f g
        hf hf_closed hg hg_closed x xStar
    dsimp only [LinearMap.id_apply] at hOpt
    have hId :=
      fenchelIdentity_kuhnTucker_iff_differentials
        f g hf hf_closed hg hg_closed x xStar
    have hidAdj (v : Fin n → ℝ) :
        (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).coordinateAdjoint v = v := by
      apply dotProduct_eq
      intro y
      calc
        _ = dotProduct y ((LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).coordinateAdjoint v) :=
          dotProduct_comm _ _
        _ = dotProduct y v := by
          rw [← LinearMap.dotProduct_coordinateAdjoint, LinearMap.id_apply]
        _ = _ := dotProduct_comm _ _
    constructor
    · rintro ⟨hxK, hxStar, hfx, hprimalDual, hdualValue⟩
      have hOptData :
          f x - g x = (⨅ z, f z - g z) ∧
            (⨅ z, f z - g z) =
              (⨆ v : Fin n → ℝ,
                concaveConjugate g v - fenchelConjugate f v) ∧
            (⨆ v : Fin n → ℝ,
                concaveConjugate g v - fenchelConjugate f v) =
              concaveConjugate g xStar - fenchelConjugate f xStar := by
        constructor
        · rw [hrawObj, hrawInf]
          have hxC : x ∈ C := hxK
          simpa [extendedIndicator_of_mem hxC] using hfx
        constructor
        · rw [hrawInf, hrawSup]
          exact hprimalDual
        · rw [hrawSup, hrawDualObj]
          simp [extendedIndicator_of_mem hxStar, hdualValue]
      have hKT := hOpt.1 (by simpa only [hidAdj] using hOptData)
      rcases hId.1 hKT with ⟨hsub, hsup⟩
      rcases (hsuper hxK).1 hsup with ⟨_, hcomp⟩
      exact ⟨hsub, hxK, hxStar, hcomp⟩
    · rintro ⟨hsub, hxK, hxStar, hcomp⟩
      have hKT : SatisfiesFenchelKuhnTuckerConditions
          (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) f g x xStar :=
        hId.2 ⟨hsub, (hsuper hxK).2 ⟨hxStar, hcomp⟩⟩
      rcases hOpt.2 hKT with ⟨hxInf, hInfSup, hSupValue⟩
      simp_rw [hidAdj] at hInfSup hSupValue
      have hfx : f x = conePrimalInfimum f K := by
        rw [hrawObj, hrawInf] at hxInf
        have hxC : x ∈ C := hxK
        simpa [extendedIndicator_of_mem hxC] using hxInf
      have hprimalDual : conePrimalInfimum f K = -coneDualInfimum f K := by
        simpa [hrawInf, hrawSup] using hInfSup
      have hdualValue : coneDualInfimum f K = fenchelConjugate f xStar := by
        rw [hrawSup, hrawDualObj] at hSupValue
        have hn : -coneDualInfimum f K = -fenchelConjugate f xStar := by
          simpa [extendedIndicator_of_mem hxStar] using hSupValue
        exact neg_inj.mp hn
      exact ⟨hxK, hxStar, hfx, hprimalDual, hdualValue⟩

/-- The positive coordinate dual of the nonnegative orthant is the nonnegative orthant. -/
theorem mem_coneDualFeasibleSet_positive_iff {n : ℕ} {xStar : Fin n → ℝ} :
    xStar ∈ coneDualFeasibleSet (ConvexCone.positive ℝ (Fin n → ℝ)) ↔ 0 ≤ xStar := by
  rw [← neg_mem_polar_iff_mem_coneDualFeasibleSet]
  have hcarrier : (ConvexCone.positive ℝ (Fin n → ℝ) : Set (Fin n → ℝ)) =
      {x | 0 ≤ x} := by
    ext x
    change x ∈ Set.Ici 0 ↔ 0 ≤ x
    rfl
  change -xStar ∈ (PointedCone.dual (-dotProductBilin ℝ ℝ)
    (ConvexCone.positive ℝ (Fin n → ℝ) : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) ↔ _
  rw [hcarrier, PointedCone.negDotProduct_dual_nonnegOrthant]
  simpa only [Set.mem_ofPred_eq, neg_nonpos]

/-- The extended indicator of the nonnegative orthant is a polyhedral convex function. -/
lemma isPolyhedralConstraintCone_positive {n : ℕ} :
    IsPolyhedralConstraintCone (n := n) (ConvexCone.positive ℝ (Fin n → ℝ)) := by
  -- Present the orthant as the intersection of the coordinate half-spaces `-z i ≤ 0`.
  let b : Fin n → Fin n → ℝ := fun i => Pi.single i (-1 : ℝ)
  let β : Fin n → ℝ := fun _ => 0
  have hpolySet :
      IsPolyhedralConvexSet n {z : Fin n → ℝ | ∀ i : Fin n, 0 ≤ z i} := by
    have hpoly :
        IsPolyhedralConvexSet n {z : Fin n → ℝ | ∀ i : Fin n, z ⬝ᵥ b i ≤ β i} := by
      simpa using
        (polyhedralConvexSet_solutionSet_linearEq_and_inequalities
          n 0 n (fun i : Fin 0 => (0 : Fin n → ℝ)) (fun i : Fin 0 => (0 : ℝ)) b β)
    have hEq :
        {z : Fin n → ℝ | ∀ i : Fin n, z ⬝ᵥ b i ≤ β i} =
          {z : Fin n → ℝ | ∀ i : Fin n, 0 ≤ z i} := by
      ext z
      constructor
      · intro hz i
        have hzi : z ⬝ᵥ b i ≤ β i := hz i
        simpa [b, β] using hzi
      · intro hz i
        have hzi : 0 ≤ z i := hz i
        simpa [b, β] using hzi
    simpa [hEq] using hpoly
  -- Convert the polyhedral set description into the indicator-function formulation used here.
  exact hpolySet.extendedIndicator

end ERealConvex
