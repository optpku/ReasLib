/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.ObjectiveSections
public import ReasLib.Analysis.Convex.Bifunction.KuhnTucker
import ReasLib.Analysis.Convex.Bifunction.PolyhedralMarginal
import ReasLib.Analysis.Convex.Bifunction.AdjointProperties
import ReasLib.Analysis.Convex.Conjugate.Recession
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Analysis.Convex.ProperFunctionOn.Jensen
public import ReasLib.Data.EReal.Function
public import ReasLib.Data.EReal.Hypograph

/-!
# Normality of convex bifunctions

For a closed proper convex bifunction, normality at zero means that the primal
marginal and the concave marginal of its adjoint each agree with their respective
closures at zero. The marginal conjugacy identities then give equality of the
primal and dual values at zero.

The sufficient conditions include interior and relative-interior domain conditions,
Kuhn–Tucker vectors at finite values, polyhedrality with consistency, nonempty
bounded objective level sets, and unique or nonempty bounded sets of optimizers.
-/

open scoped Matrix

namespace Rockafellar

open ERealFunction

private theorem zero_mem_interior_conjugate_of_bounded_sublevel {m : ℕ}
    {g : (Fin m → ℝ) → EReal} (hg : ClosedConvexFunction g)
    (hbot : ∀ u, g u ≠ ⊥) {r : ℝ}
    (hne : (realSublevelSet g r).Nonempty)
    (hb : Bornology.IsBounded (realSublevelSet g r)) :
    (0 : Fin m → ℝ) ∈
      interior (effectiveDomain Set.univ (ERealConvex.fenchelConjugate g)) := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin m)
  let f := g ∘ e
  obtain ⟨u, hu⟩ := hne
  have hgProper : ProperConvexFunctionOn Set.univ g :=
    ⟨hg.1, ⟨(u, r), mem_epigraph_univ_iff.mpr hu⟩, fun x _ => hbot x⟩
  have hproper : IsProperExtendedRealFunction f :=
    ⟨fun x => hbot (e x), ⟨e.symm u, by
      change g (e (e.symm u)) < ⊤
      rw [e.apply_symm_apply]
      exact lt_of_le_of_lt hu (EReal.coe_lt_top r)⟩⟩
  have hconv : IsConvex f :=
    ((isConvex_iff_two_weights g).2 ((properJensenConvex_iff g).2 hgProper).2).comp_linearMap
      e.toLinearMap
  have hclosed : LowerSemicontinuous f := hg.2.comp e.continuous
  have hne' : (realSublevelSet f r).Nonempty :=
    ⟨e.symm u, by simpa [f, realSublevelSet] using hu⟩
  have himage : e.symm '' realSublevelSet g r = realSublevelSet f r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [f, realSublevelSet] using hy
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
  have hb' : Bornology.IsBounded (realSublevelSet f r) := by
    rw [← himage]
    exact (ContinuousLinearEquiv.lipschitzWith e.symm).isBounded_image hb
  have hclosedSub (a : ℝ) : IsClosed (realSublevelSet f a) :=
    (lowerSemicontinuous_iff_isClosed_real_sublevelSets f).1 hclosed a
  have hcone : Set.rayRecessionCone ℝ (realSublevelSet f r) = {0} :=
    (bounded_iff_recessionCone_eq_singleton_zero hne' (hclosedSub r)
      (hconv.convex_realSublevelSet r)).1 hb'
  have hall (a : ℝ) : Bornology.IsBounded (realSublevelSet f a) := by
    by_cases ha : (realSublevelSet f a).Nonempty
    · apply (bounded_iff_recessionCone_eq_singleton_zero ha (hclosedSub a)
        (hconv.convex_realSublevelSet a)).2
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr Set.zero_mem_rayRecessionCone)
      rw [← hcone]
      exact (rayRecessionCone_sublevel_subset_recessionConeEReal hproper hconv hclosed ha).trans
        (recessionConeEReal_subset_rayRecessionCone_sublevel hconv)
    · rw [Set.not_nonempty_iff_eq_empty.mp ha]
      exact Bornology.isBounded_empty
  have hInterior := (bounded_sublevels_iff_zero_mem_interior_conjugate_domain
    hproper hconv hclosed).1 hall
  let d := (((dotProductEquiv ℝ (Fin m)).trans e.toLinearEquiv.dualMap).trans
    (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ (EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin m)))).toContinuousLinearEquiv
  have hconj (v : Fin m → ℝ) :
      conjugate_function_strongDual f (d v) = ERealConvex.fenchelConjugate g v := by
    rw [conjugate_function_strongDual_apply, conjugate_function_apply,
      ERealConvex.fenchelConjugate_eq_conjugate_function, conjugate_function_apply]
    congr 1
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨e.symm y, ?_⟩
      change ((dotProductEquiv ℝ (Fin m) v (e (e.symm y)) : ℝ) : EReal) -
        g (e (e.symm y)) = _
      rw [e.apply_symm_apply]
  have hdom : d ⁻¹' effective_domain (conjugate_function_strongDual f) =
      effectiveDomain Set.univ (ERealConvex.fenchelConjugate g) := by
    ext v
    change conjugate_function_strongDual f (d v) < ⊤ ↔ _
    simp [hconj, effectiveDomain_eq]
  rw [← hdom]
  change (0 : Fin m → ℝ) ∈ interior
    (d.toHomeomorph ⁻¹' effective_domain (conjugate_function_strongDual f))
  rw [← d.toHomeomorph.preimage_interior]
  exact show d 0 ∈ _ from by simpa using hInterior

private theorem zero_mem_interior_domain_of_closure {m : ℕ}
    {p : (Fin m → ℝ) → EReal} (hp : ProperConvexFunctionOn Set.univ p)
    (h : (0 : Fin m → ℝ) ∈ interior (effectiveDomain Set.univ (convexFunctionClosure p))) :
    (0 : Fin m → ℝ) ∈ interior (effectiveDomain Set.univ p) := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin m)
  let D := e ⁻¹' effectiveDomain Set.univ p
  let K := e ⁻¹' effectiveDomain Set.univ (convexFunctionClosure p)
  have hK : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K := by
    rw [show interior K = e ⁻¹' interior (effectiveDomain Set.univ (convexFunctionClosure p))
      from (e.toHomeomorph.preimage_interior _).symm]
    simpa using h
  have hDconv : Convex ℝ D := (effectiveDomain_convex hp.1).linear_preimage e.toLinearMap
  have hDK : closure K = closure D := (convexFunctionClosure_domain_spec hp).2.2.1
  have hClosure : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (closure D) := by
    rw [← hDK]
    exact interior_mono subset_closure hK
  have hD : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior D := by
    refine isOpen_interior.subset_interior_iff.mpr ?_ hClosure
    intro x hx
    have hri := interior_subset_intrinsicInterior (𝕜 := ℝ) hx
    rw [hDconv.intrinsicInterior_closure] at hri
    exact intrinsicInterior_subset hri
  have hpre : interior D = e ⁻¹' interior (effectiveDomain Set.univ p) :=
    (e.toHomeomorph.preimage_interior _).symm
  rw [hpre] at hD
  simpa using hD

/-- For a closed proper convex bifunction, a bounded nonempty real sublevel of the signed
Fenchel conjugate of the primal marginal, together with dual consistency, ensures strict
primal consistency. The same conclusion holds when its minimum set is bounded and nonempty
and the adjoint objective attains the dual value. -/
public theorem primalStrictConsistency_of_boundedDualData {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (hProper : ProperConvexBifunction F.1) :
    let p := convexProgramAssociatedWith F.1
    let A := adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩
    let q := concaveProgramAssociatedWith A
    let g := fun uStar => ERealConvex.fenchelConjugate p (-uStar)
    ((∃ α : ℝ, (realSublevelSet g α).Nonempty ∧
        Bornology.IsBounded (realSublevelSet g α) ∧ q 0 ≠ ⊥) ∨
      ({uStar | g uStar = ⨅ v, g v}.Nonempty ∧
        Bornology.IsBounded {uStar | g uStar = ⨅ v, g v} ∧
        ∃ uStar, A.1 0 uStar = q 0)) →
    p 0 ≠ ⊤ ∧ (0 : Fin m → ℝ) ∈ interior (effectiveDomain Set.univ p) := by
  intro p A q g hData
  by_cases hmZero : m = 0
  · subst hmZero
    have hPrimalCons : p 0 ≠ ⊤ := by
      intro hTop
      obtain ⟨z, hz⟩ := hProper.2.1.2
      apply hz
      apply top_unique
      rw [← hTop]
      change p 0 ≤ F.1 (fun i : Fin 0 => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd 0 j))
      rw [show (fun i : Fin 0 => z (Fin.castAdd n i)) = 0 from Subsingleton.elim _ _]
      exact sInf_le (Set.mem_range_self _)
    have hDomUniv : effectiveDomain Set.univ p = Set.univ := by
      ext u
      refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
      rw [show u = 0 from Subsingleton.elim _ _, effectiveDomain_eq]
      exact ⟨Set.mem_univ _, lt_top_iff_ne_top.mpr hPrimalCons⟩
    exact ⟨hPrimalCons, by simp [hDomUniv]⟩
  have hpConv : ConvexFunction p := Bifunction.convex_primalValue ⟨F.1, F.2.1⟩
  have hgEq : g = fun uStar => -A.1 0 uStar :=
    Bifunction.fenchelConjugate_primalValue_comp_neg_eq_negAdjoint ⟨F.1, F.2.1⟩
  have hgPrecomp : ERealConvex.fenchelConjugate (fun u => p (-u)) = g :=
    funext (ERealConvex.fenchelConjugate_comp_neg p)
  have hgClosed : ClosedConvexFunction g := by
    rw [← hgPrecomp]
    have h := fenchelConjugate_closedConvex (n := m) (f := fun u => p (-u))
    exact ⟨h.2, h.1⟩
  have hAdjProper := (Bifunction.convexAdjoint_proper_iff ⟨F.1, F.2.1⟩).2 hProper
  have hgNeBot (uStar : Fin m → ℝ) : g uStar ≠ ⊥ := by
    rw [hgEq]
    change -adjointOfConvexBifunction ⟨F.1, F.2.1⟩ 0 uStar ≠ ⊥
    simpa [bifunctionGraphFunction, ← Pi.zero_def] using
      hAdjProper.2.1.1 (Fin.append (0 : Fin n → ℝ) uStar)
  obtain ⟨r, hne, hb⟩ : ∃ r : ℝ,
      (realSublevelSet g r).Nonempty ∧ Bornology.IsBounded (realSublevelSet g r) := by
    rcases hData with ⟨r, hne, hb, _⟩ | ⟨⟨u, hu⟩, hb, _⟩
    · exact ⟨r, hne, hb⟩
    change g u = ⨅ v, g v at hu
    have huTop : g u ≠ ⊤ := by
      intro h
      have hall (v : Fin m → ℝ) : g v = ⊤ :=
        top_unique (calc
          ⊤ = g u := h.symm
          _ = ⨅ y, g y := hu
          _ ≤ g v := iInf_le g v)
      have huniv : {v | g v = ⨅ y, g y} = Set.univ := by ext v; simp [hall]
      rw [huniv] at hb
      let i : Fin m := ⟨0, Nat.pos_of_ne_zero hmZero⟩
      have hEval : Function.eval i '' (Set.univ : Set (Fin m → ℝ)) = Set.univ := by
        ext t
        exact ⟨fun _ => Set.mem_univ _, fun _ =>
          ⟨Function.update 0 i t, Set.mem_univ _, by simp⟩⟩
      exact (NormedSpace.unbounded_univ (𝕜 := ℝ) (E := ℝ))
        (hEval ▸ hb.image_eval i)
    let r := (g u).toReal
    have hr : (r : EReal) = g u := EReal.coe_toReal huTop (hgNeBot u)
    refine ⟨r, ⟨u, le_of_eq hr.symm⟩, hb.subset ?_⟩
    intro v hv
    change g v ≤ (r : EReal) at hv
    exact le_antisymm (hv.trans_eq (hr.trans hu)) (iInf_le g v)
  have hInterior := zero_mem_interior_conjugate_of_bounded_sublevel hgClosed hgNeBot hne hb
  have hpStarProper : ProperConvexFunctionOn Set.univ (ERealConvex.fenchelConjugate p) := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨(fenchelConjugate_closedConvex m p).2, ⟨(-u, r), mem_epigraph_univ_iff.mpr hu⟩,
      fun u _ => by simpa [g] using hgNeBot (-u)⟩
  have hpProper := (fenchelConjugate_proper_iff m p hpConv).1 hpStarProper
  have hFenchelEq : ERealConvex.fenchelConjugate g =
      fun u => convexFunctionClosure p (-u) := by
    funext u
    change ERealConvex.fenchelConjugate
      (fun v => ERealConvex.fenchelConjugate p (-v)) u = _
    rw [ERealConvex.fenchelConjugate_comp_neg]
    exact congrFun (ERealConvex.biconjugate_eq_convexFunctionClosure hpConv) (-u)
  have hSetEq : effectiveDomain Set.univ (ERealConvex.fenchelConjugate g) =
      (Homeomorph.neg (Fin m → ℝ)) ⁻¹' effectiveDomain Set.univ (convexFunctionClosure p) := by
    ext u
    simp [effectiveDomain_eq, hFenchelEq]
  rw [hSetEq, ← Homeomorph.preimage_interior] at hInterior
  have hActual := zero_mem_interior_domain_of_closure hpProper (by simpa using hInterior)
  exact ⟨by simpa [effectiveDomain_eq, lt_top_iff_ne_top] using interior_subset hActual, hActual⟩

/-- For a closed proper convex bifunction, both marginal values at zero agree with their
respective closures if the adjoint is polyhedral concave with dual value above `⊥`, if
its objective has a nonempty bounded real superlevel, or if its dual maximizers form a
nonempty bounded set. -/
public theorem normality_of_dualPolyhedralOrBounded {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (hProper : ProperConvexBifunction F.1) :
    let p := convexProgramAssociatedWith F.1
    let A := adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩
    let q := concaveProgramAssociatedWith A
    ((PolyhedralConcaveBifunction A.1 ∧ q 0 ≠ ⊥) ∨
      (∃ β : ℝ, {uStar | (β : EReal) ≤ A.1 0 uStar}.Nonempty ∧
        Bornology.IsBounded {uStar | (β : EReal) ≤ A.1 0 uStar}) ∨
      ({uStar | A.1 0 uStar = q 0}.Nonempty ∧
        Bornology.IsBounded {uStar | A.1 0 uStar = q 0})) →
    convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 := by
  intro p A q hDual
  have hConj := Bifunction.objectiveSection_conjugacies ⟨F.1, F.2.1⟩
  have hPrimalClosure : convexFunctionClosure p 0 = q 0 := by
    have h := congrArg Neg.neg (congrFun hConj.2.1 0)
    simpa only [p, q, A, adjointOfConvexBifunctionAsConcave, concaveProgramAssociatedWith,
      ERealConvex.concaveConjugate_zero, sSup_range, neg_neg] using h.symm
  obtain ⟨hSlice, hDualSlice⟩ := hConj.2.2 ⟨F.2, hProper⟩
  have hDualClosure : concaveClosure q 0 = p 0 := by
    have h := congrArg Neg.neg (congrFun hDualSlice 0)
    simpa only [p, q, A, convexProgramAssociatedWith, sInf_range,
      fenchelConjugate_zero_eq_neg_iInf, neg_neg] using h.symm
  have hWeak : q 0 ≤ p 0 := hPrimalClosure.ge.trans (convexFunctionClosure_le_self p 0)
  suffices hValue : p 0 = q 0 from
    ⟨hPrimalClosure.trans hValue.symm, hDualClosure.trans hValue⟩
  rcases hDual with ⟨hPoly, hNeBot⟩ | hBounded
  · by_cases hTop : q 0 = ⊤
    · exact (top_unique (hTop ▸ hWeak)).trans hTop.symm
    obtain ⟨x, _, _, hx⟩ :=
      Bifunction.exists_dualKuhnTucker_of_polyhedralAdjoint F hProper hPoly ⟨hTop, hNeBot⟩
    refine le_antisymm ?_ hWeak
    calc
      p 0 ≤ F.1 0 x := sInf_le (Set.mem_range_self x)
      _ = ERealConvex.fenchelConjugate (fun xStar => -q xStar) x := (congrFun hSlice x).symm
      _ = q 0 := by
        simpa only [ERealConvex.fenchelConjugate, sub_eq_add_neg, neg_neg, dotProduct_comm] using hx
  let g := fun uStar => ERealConvex.fenchelConjugate p (-uStar)
  have hg : g = fun uStar => -A.1 0 uStar :=
    Bifunction.fenchelConjugate_primalValue_comp_neg_eq_negAdjoint ⟨F.1, F.2.1⟩
  have hStrict := primalStrictConsistency_of_boundedDualData F hProper
  have hInt : (0 : Fin m → ℝ) ∈ interior (effectiveDomain Set.univ p) := by
    rcases hBounded with ⟨β, hne, hb⟩ | ⟨hne, hb⟩
    · have hSet : realSublevelSet g (-β) = {uStar | (β : EReal) ≤ A.1 0 uStar} := by
        ext u
        change g u ≤ ((-β : ℝ) : EReal) ↔ (β : EReal) ≤ A.1 0 u
        rw [hg, EReal.coe_neg, EReal.neg_le_neg_iff]
      obtain ⟨u, hu⟩ := hne
      have hCons : q 0 ≠ ⊥ :=
        ne_of_gt ((EReal.bot_lt_coe β).trans_le (hu.trans (le_sSup (Set.mem_range_self u))))
      exact (hStrict (Or.inl ⟨-β, hSet.symm ▸ ⟨u, hu⟩, hSet.symm ▸ hb, hCons⟩)).2
    · have hInf : (⨅ v, g v) = -q 0 := by
        rw [hg]
        simpa [q, concaveProgramAssociatedWith, sSup_range] using
          (congrArg Neg.neg (ereal_iSup_neg_eq_neg_iInf
            (fun v => -A.1 0 v))).symm
      have hSet : {uStar | g uStar = ⨅ v, g v} = {uStar | A.1 0 uStar = q 0} := by
        ext u
        change g u = (⨅ v, g v) ↔ _
        rw [hInf, hg]
        simp
      exact (hStrict (Or.inr ⟨hSet.symm ▸ hne, hSet.symm ▸ hb, hne⟩)).2
  have hpConv := Bifunction.convex_primalValue (⟨F.1, F.2.1⟩ : {f // ConvexBifunction f})
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin m)
  let D := e ⁻¹' effectiveDomain Set.univ p
  have hInt' : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior D := by
    rw [show interior D = e ⁻¹' interior (effectiveDomain Set.univ p)
      from (e.toHomeomorph.preimage_interior _).symm]
    simpa using hInt
  have hRi : (0 : EuclideanSpace ℝ (Fin m)) ∈ euclideanRelativeInterior m D := by
    rw [euclideanRelativeInterior_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior hInt'
  have hAgree : convexFunctionClosure p 0 = p 0 := by
    by_cases hp : ProperConvexFunctionOn Set.univ p
    · exact (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri hp).2 0 hRi
    · exact convexFunctionClosure_agrees_on_ri_of_improper ⟨hpConv, hp⟩ 0 hRi
  exact hAgree.symm.trans hPrimalClosure

end Rockafellar

namespace Bifunction

open ERealFunction

private theorem zero_closure_values {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (hProper : ProperConvexBifunction F.1) :
    let p := convexProgramAssociatedWith F.1
    let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩)
    convexFunctionClosure p 0 = q 0 ∧ concaveClosure q 0 = p 0 := by
  intro p q
  have hConj := objectiveSection_conjugacies ⟨F.1, F.2.1⟩
  constructor
  · have h := congrArg Neg.neg (congrFun hConj.2.1 0)
    simpa only [p, q, adjointOfConvexBifunctionAsConcave, concaveProgramAssociatedWith,
      ERealConvex.concaveConjugate_zero, sSup_range, neg_neg] using h.symm
  · have h := congrArg Neg.neg (congrFun (hConj.2.2 ⟨F.2, hProper⟩).2 0)
    simpa only [p, q, convexProgramAssociatedWith, sInf_range,
      fenchelConjugate_zero_eq_neg_iInf, neg_neg] using h.symm

private theorem closure_at_zero_of_mem_ri {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) (h : (0 : Fin n → ℝ) ∈
      euclideanRelativeInterior_fin n (effectiveDomain Set.univ f)) :
    convexFunctionClosure f 0 = f 0 := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)
  have hSet : e.symm '' effectiveDomain Set.univ f = e ⁻¹' effectiveDomain Set.univ f := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
  have hRi := mem_euclideanRelativeInterior_fin_iff.mp h
  rw [hSet, map_zero] at hRi
  by_cases hp : ProperConvexFunctionOn Set.univ f
  · exact (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri hp).2 0 hRi
  · exact convexFunctionClosure_agrees_on_ri_of_improper ⟨hf, hp⟩ 0 hRi

private theorem normality_of_dualRelativeInterior {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (hProper : ProperConvexBifunction F.1) :
    let p := convexProgramAssociatedWith F.1
    let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩)
    (0 : Fin n → ℝ) ∈ euclideanRelativeInterior_fin n (extendedRealEffectiveDomain q) →
      convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 := by
  intro p q h
  let g := fun xStar => -q xStar
  have hg : ConvexFunction g :=
    (perturbationFunction_concave_and_effectiveDomain_eq_bifunctionDomain
      (G := adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩)).1
  have hDom : effectiveDomain Set.univ g = extendedRealEffectiveDomain q := by
    ext xStar
    simp [effectiveDomain_eq, extendedRealEffectiveDomain, g, lt_top_iff_ne_top, bot_lt_iff_ne_bot]
  have hAgree := closure_at_zero_of_mem_ri hg (hDom.symm ▸ h)
  have hDual : concaveClosure q 0 = q 0 := by
    change -convexFunctionClosure g 0 = q 0
    rw [hAgree]
    simp [g]
  obtain ⟨hP, hQ⟩ := zero_closure_values F hProper
  exact ⟨hP.trans (hDual.symm.trans hQ), hDual⟩

private theorem primal_shift_eq_adjoint {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (uStar : Fin m → ℝ) :
    sInf (Set.range fun u : Fin m → ℝ =>
      convexProgramAssociatedWith F.1 u - ((u ⬝ᵥ uStar : ℝ) : EReal)) =
      adjointOfConvexBifunction F 0 (-uStar) := by
  rw [← concaveConjugate_neg_primalValue]
  simp [ERealConvex.concaveConjugate, ERealFunction.concaveConjugate, sub_eq_add_neg, add_comm]

/-- Both marginal values of a closed proper convex bifunction agree with their closures
at zero if the bifunction is polyhedral with primal value below positive infinity,
if the primal objective has a nonempty bounded real sublevel, or if its minimizers
form a nonempty bounded set. -/
public theorem normality_of_primalPolyhedralOrBounded {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (hProper : ProperConvexBifunction F.1) :
    let p := convexProgramAssociatedWith F.1
    let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩)
    ((PolyhedralConvexBifunction F.1 ∧ p 0 ≠ ⊤) ∨
      (∃ α : ℝ, (realSublevelSet (F.1 0) α).Nonempty ∧
        Bornology.IsBounded (realSublevelSet (F.1 0) α)) ∨
      ({x | F.1 0 x = ⨅ y, F.1 0 y}.Nonempty ∧
        Bornology.IsBounded {x | F.1 0 x = ⨅ y, F.1 0 y})) →
    convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 := by
  intro p q hTerminal
  obtain ⟨hP, hQ⟩ := zero_closure_values F hProper
  have hWeak : q 0 ≤ p 0 := hP.ge.trans (convexFunctionClosure_le_self p 0)
  have ofValueEq (h : p 0 = q 0) :
      convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 :=
    ⟨hP.trans h.symm, hQ.trans h⟩
  let C : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F} := ⟨F.1, F.2.1⟩
  let A := adjointOfConvexBifunctionAsConcave C
  rcases hTerminal with ⟨hPoly, hTop⟩ | hBounded
  · apply ofValueEq
    by_cases hBot : p 0 = ⊥
    · exact hBot.trans (bot_unique (hWeak.trans_eq hBot)).symm
    obtain ⟨uStar, _, _, hSupport⟩ :=
      exists_multiplier_of_polyhedralGraph F.1 hPoly.2 ⟨hTop, hBot⟩
    refine le_antisymm ?_ hWeak
    calc
      p 0 ≤ sInf (Set.range fun u : Fin m → ℝ =>
          p u - ((u ⬝ᵥ (-uStar) : ℝ) : EReal)) := by
        apply le_sInf
        rintro _ ⟨u, rfl⟩
        simpa [p, marginalValue, convexProgramAssociatedWith, dotProductEquiv_apply_apply,
          sub_eq_add_neg, dotProduct_comm]
          using hSupport u
      _ = A.1 0 uStar := by
        change _ = adjointOfConvexBifunction C 0 uStar
        simpa only [p, C, neg_neg] using primal_shift_eq_adjoint C (-uStar)
      _ ≤ q 0 := le_sSup (Set.mem_range_self uStar)
  let f := F.1 0
  let g := fun xStar => -q xStar
  obtain ⟨hSection, hConjugate⟩ := (objectiveSection_conjugacies C).2.2 ⟨F.2, hProper⟩
  have hfBot (x : Fin n → ℝ) : f x ≠ ⊥ := by
    simpa [f, bifunctionGraphFunction, ← Pi.zero_def] using
      hProper.2.1.1 (Fin.append (0 : Fin m → ℝ) x)
  have hfClosed : ClosedConvexFunction f := by
    rw [← show ERealConvex.fenchelConjugate g = f from hSection]
    have h := fenchelConjugate_closedConvex n g
    exact ⟨h.2, h.1⟩
  have ofSublevel (r : ℝ) (hne : (realSublevelSet f r).Nonempty)
      (hb : Bornology.IsBounded (realSublevelSet f r)) :
      convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 := by
    have ⟨x, hx⟩ := hne
    have hfProper : ProperConvexFunctionOn Set.univ f :=
      ⟨hfClosed.1, ⟨(x, r), mem_epigraph_univ_iff.mpr hx⟩, fun x _ => hfBot x⟩
    have hgConv : ConvexFunction g :=
      (perturbationFunction_concave_and_effectiveDomain_eq_bifunctionDomain (G := A)).1
    have hgProper : ProperConvexFunctionOn Set.univ g :=
      (fenchelConjugate_proper_iff n g hgConv).1 (hSection.symm ▸ hfProper)
    have hInterior := Rockafellar.zero_mem_interior_conjugate_of_bounded_sublevel hfClosed hfBot hne hb
    rw [show ERealConvex.fenchelConjugate f = convexFunctionClosure g from by
      simpa [concaveClosure, g] using hConjugate] at hInterior
    have hActual := Rockafellar.zero_mem_interior_domain_of_closure hgProper hInterior
    have hDom : effectiveDomain Set.univ g = extendedRealEffectiveDomain q := by
      ext xStar
      simp [effectiveDomain_eq, extendedRealEffectiveDomain, g, lt_top_iff_ne_top, bot_lt_iff_ne_bot]
    rw [hDom] at hActual
    exact normality_of_dualRelativeInterior F hProper
      (by rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]; exact interior_subset_intrinsicInterior hActual)
  rcases hBounded with ⟨r, hne, hb⟩ | ⟨⟨x, hx⟩, hb⟩
  · exact ofSublevel r hne hb
  change f x = (⨅ y, f y) at hx
  by_cases hTop : f x = ⊤
  · have hAllTop (y : Fin n → ℝ) : f y = ⊤ :=
      top_unique (hTop.symm.le.trans (hx.le.trans (iInf_le f y)))
    by_cases hn : n = 0
    · subst n
      apply ofValueEq
      have hPrimal : p 0 = f 0 := by
        change sInf (Set.range f) = f 0
        exact le_antisymm (sInf_le (Set.mem_range_self 0))
          (le_sInf (by rintro _ ⟨y, rfl⟩; rw [Subsingleton.elim y 0]))
      have hAtZero : ERealConvex.fenchelConjugate g 0 = f 0 := congrFun hSection 0
      rw [hPrimal, ← hAtZero]
      unfold ERealConvex.fenchelConjugate
      have hConst : (fun z : Fin 0 → ℝ => (((z ⬝ᵥ (0 : Fin 0 → ℝ) : ℝ) : EReal) - g z)) =
          fun _ => q 0 := by
        funext z
        rw [Subsingleton.elim z 0]
        simp [g]
      rw [hConst]
      simp
    · have hUniv : {y | F.1 0 y = ⨅ z, F.1 0 z} = Set.univ := by
        ext y
        simp [show ∀ z, F.1 0 z = ⊤ from hAllTop]
      rw [hUniv] at hb
      let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hEval : Function.eval i '' (Set.univ : Set (Fin n → ℝ)) = Set.univ := by
        ext t
        exact ⟨fun _ => Set.mem_univ _, fun _ =>
          ⟨Function.update 0 i t, Set.mem_univ _, by simp⟩⟩
      exact ((NormedSpace.unbounded_univ (𝕜 := ℝ) (E := ℝ)) (hEval ▸ hb.image_eval i)).elim
  · let r := (f x).toReal
    have hr : (r : EReal) = f x := EReal.coe_toReal hTop (hfBot x)
    refine ofSublevel r ⟨x, hr.ge⟩ (hb.subset ?_)
    intro y hy
    change f y ≤ (r : EReal) at hy
    exact le_antisymm (hy.trans_eq (hr.trans hx)) (iInf_le f y)

/-- A closed convex bifunction satisfies these normality criteria when it is proper and
one of the primal or dual consistency, finite multiplier, polyhedral consistency,
bounded real level set, or unique or bounded nonempty optimizer conditions holds. -/
@[expose] public def SufficientForNormality {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F}) : Prop :=
  let C : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F} := ⟨F.1, F.2.1⟩
  let p := convexProgramAssociatedWith F.1
  let A := adjointOfConvexBifunctionAsConcave C
  let q := concaveProgramAssociatedWith A
  let primalOpt := {x | F.1 0 x = ⨅ y, F.1 0 y}
  let dualOpt := {u | A.1 0 u = q 0}
  ProperConvexBifunction F.1 ∧
    ((p 0 ≠ ⊤ ∧ (0 : Fin m → ℝ) ∈ euclideanRelativeInterior_fin m (effectiveDomain Set.univ p)) ∨
      (p 0 ≠ ⊤ ∧ (0 : Fin m → ℝ) ∈ interior (effectiveDomain Set.univ p)) ∨
      (q 0 ≠ ⊥ ∧ (0 : Fin n → ℝ) ∈ euclideanRelativeInterior_fin n (extendedRealEffectiveDomain q)) ∨
      (q 0 ≠ ⊥ ∧ (0 : Fin n → ℝ) ∈ interior (extendedRealEffectiveDomain q)) ∨
      ((p 0 ≠ ⊤ ∧ p 0 ≠ ⊥) ∧ ∃ uStar, IsPrimalKuhnTuckerVector C uStar) ∨
      ((q 0 ≠ ⊤ ∧ q 0 ≠ ⊥) ∧ ∃ x, IsDualKuhnTuckerVector C x) ∨
      (PolyhedralConvexBifunction F.1 ∧ p 0 ≠ ⊤) ∨
      (PolyhedralConcaveBifunction A.1 ∧ q 0 ≠ ⊥) ∨
      (∃ α : ℝ, (realSublevelSet (F.1 0) α).Nonempty ∧
        Bornology.IsBounded (realSublevelSet (F.1 0) α)) ∨
      (∃ β : ℝ, {u | (β : EReal) ≤ A.1 0 u}.Nonempty ∧
        Bornology.IsBounded {u | (β : EReal) ≤ A.1 0 u}) ∨
      (∃ x, primalOpt = {x}) ∨
      (primalOpt.Nonempty ∧ Bornology.IsBounded primalOpt) ∨
      (∃ u, dualOpt = {u}) ∨
      (dualOpt.Nonempty ∧ Bornology.IsBounded dualOpt))

/-- The primal and adjoint marginal values at zero agree with their respective closures
under any of the sufficient normality criteria for a closed convex bifunction. -/
public theorem normality_of_sufficientConditions {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (h : SufficientForNormality F) :
    let p := convexProgramAssociatedWith F.1
    let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩)
    convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 := by
  intro p q
  let C : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F} := ⟨F.1, F.2.1⟩
  let A := adjointOfConvexBifunctionAsConcave C
  obtain ⟨hProper, hCases⟩ := h
  obtain ⟨hP, hQ⟩ := zero_closure_values F hProper
  have ofValueEq (hEq : p 0 = q 0) :
      convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 :=
    ⟨hP.trans hEq.symm, hQ.trans hEq⟩
  have ofPrimalRi (hRi : (0 : Fin m → ℝ) ∈
      euclideanRelativeInterior_fin m (effectiveDomain Set.univ p)) :
      convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 :=
    ofValueEq ((closure_at_zero_of_mem_ri (convex_primalValue C) hRi).symm.trans hP)
  rcases hCases with hStrongP | hStrictP | hStrongD | hStrictD | hPrimalKT | hDualKT |
    hPolyP | hPolyD | hSublevel | hSuperlevel | hUniqueP | hBoundedP | hUniqueD | hBoundedD
  · exact ofPrimalRi hStrongP.2
  · apply ofPrimalRi
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior hStrictP.2
  · exact normality_of_dualRelativeInterior F hProper hStrongD.2
  · apply normality_of_dualRelativeInterior F hProper
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior hStrictD.2
  · obtain ⟨_, uStar, huStar⟩ := hPrimalKT
    have hOpt : A.1 0 (-uStar) = q 0 := neg_dualOptimal_of_primalKuhnTucker F huStar
    obtain ⟨_, _, _, hShift⟩ := huStar
    exact ofValueEq (hShift.symm.trans ((primal_shift_eq_adjoint C uStar).trans hOpt))
  · obtain ⟨_, x, hx⟩ := hDualKT
    have hOpt : F.1 0 x = ⨅ y, F.1 0 y := primalOptimal_of_dualKuhnTucker F hx
    obtain ⟨_, _, hTilt⟩ := hx
    have hSection := ((objectiveSection_conjugacies C).2.2 ⟨F.2, hProper⟩).1
    apply ofValueEq
    calc
      p 0 = F.1 0 x := by simpa only [p, convexProgramAssociatedWith, sInf_range] using hOpt.symm
      _ = ERealConvex.fenchelConjugate (fun xStar => -q xStar) x := (congrFun hSection x).symm
      _ = q 0 := by
        simpa only [ERealConvex.fenchelConjugate, sub_eq_add_neg, neg_neg, dotProduct_comm] using hTilt
  · exact normality_of_primalPolyhedralOrBounded F hProper (Or.inl hPolyP)
  · exact Rockafellar.normality_of_dualPolyhedralOrBounded F hProper (Or.inl hPolyD)
  · exact normality_of_primalPolyhedralOrBounded F hProper (Or.inr (Or.inl hSublevel))
  · exact Rockafellar.normality_of_dualPolyhedralOrBounded F hProper (Or.inr (Or.inl hSuperlevel))
  · obtain ⟨x, hx⟩ := hUniqueP
    apply normality_of_primalPolyhedralOrBounded F hProper
    refine Or.inr (Or.inr ?_)
    rw [hx]
    exact ⟨Set.singleton_nonempty x, Bornology.isBounded_singleton⟩
  · exact normality_of_primalPolyhedralOrBounded F hProper (Or.inr (Or.inr hBoundedP))
  · obtain ⟨u, hu⟩ := hUniqueD
    apply Rockafellar.normality_of_dualPolyhedralOrBounded F hProper
    refine Or.inr (Or.inr ?_)
    rw [hu]
    exact ⟨Set.singleton_nonempty u, Bornology.isBounded_singleton⟩
  · exact Rockafellar.normality_of_dualPolyhedralOrBounded F hProper (Or.inr (Or.inr hBoundedD))

end Bifunction
