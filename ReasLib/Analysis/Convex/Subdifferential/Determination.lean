/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.LineRestriction
import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import ReasLib.Analysis.Convex.Subdifferential.LinearPrecomp
import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Determination of convex functions by their subdifferentials

`ERealConvex.exists_addReal_of_subgradients_subset` shows that if the
coordinate subdifferential of one closed proper convex function is contained
in that of another at every point, the functions differ by a real additive
constant. Consequently the subdifferentials are equal everywhere.

The argument fixes the constant at a relative-interior point of the first
effective domain, then uses restrictions to lines through that point to
compare finite values and to show that both functions are infinite off the
first effective domain.
-/

public section

open scoped Topology Pointwise

namespace ERealConvex

/-- The linear restriction of a normalized proper convex potential has a supporting slope at zero
when its anchor belongs to the relative interior of the effective domain. -/
private theorem translatedLine_subgradients_nonempty_at_zero
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (x0 : Fin n → ℝ)
    (A : (Fin 1 → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hx0FiniteF : f x0 ≠ (⊤ : EReal) ∧ f x0 ≠ (⊥ : EReal))
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hx0ri : x0 ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) :
    Set.Nonempty
      (subgradientInequalitySet
        (fun s => translatedDifferenceFunctionAt f x0 (A s)) (fun _ : Fin 1 => 0)) := by
  let H : (Fin n → ℝ) → EReal := translatedDifferenceFunctionAt f x0
  have hHproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) H :=
    ERealConvex.translatedDifference_properConvex (f := f) hproperF x0 hx0FiniteF
  have hZeroRi :
      (0 : Fin n → ℝ) ∈ euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) H) := by
    -- Translating the relative-interior anchor sends `x0` to the origin.
    simpa [H] using
      ERealConvex.zero_mem_ri_translatedDifference
        (hproper := hproperF) hx0ri
  have hSubNonemptyH : Set.Nonempty (subgradientInequalitySet H 0) := by
    -- The relative-interior point has a nonempty ambient subdifferential.
    exact
      (ERealConvex.subdifferential_domain_spec
        H hHproper 0).2.1 hZeroRi |>.1
  rcases hSubNonemptyH with ⟨yStar, hyStar⟩
  have hRange : ∃ z, A z ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ H) :=
    ⟨0, by simpa only [map_zero] using hZeroRi⟩
  change (subgradientInequalitySet (fun z => H (A z)) (0 : Fin 1 → ℝ)).Nonempty
  rw [subgradientInequalitySet_precomp_eq_dualMap_image H A hHproper hRange, map_zero]
  exact ⟨A.dualMap yStar, ⟨yStar, hyStar, rfl⟩⟩

/-- A slope at the left endpoint of a finite secant is bounded above by the secant slope.
A finite lower constraint in the negative direction and an infinite positive derivative
violate this bound if the supporting slopes are included in those of the secant's potential. -/
private theorem scalar_cutoff_contradiction
    (F G : (Fin 1 → ℝ) → EReal)
    (hproperF : ProperConvexFunctionOn Set.univ F)
    (hproperG : ProperConvexFunctionOn Set.univ G)
    {τ : ℝ}
    (hDomF : τ ∈ ERealFunction.scalarEffectiveDomain F)
    (hDomG : τ ∈ ERealFunction.scalarEffectiveDomain G)
    (hOneG : (1 : ℝ) ∈ ERealFunction.scalarEffectiveDomain G)
    (hτ : τ < 1)
    (hsubset :
      {ξ : ℝ | dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈
        subgradientInequalitySet F (fun _ : Fin 1 => τ)} ⊆
      {ξ : ℝ | dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈
        subgradientInequalitySet G (fun _ : Fin 1 => τ)})
    {ξ : ℝ}
    (hStart : ((-ξ : ℝ) : EReal) ≤
      upperDirectionalDerivativeAt F (fun _ : Fin 1 => τ) (fun _ : Fin 1 => -1))
    (hRight : upperDirectionalDerivativeAt F (fun _ : Fin 1 => τ) (fun _ : Fin 1 => 1) = ⊤) :
    False := by
  let x : Fin 1 → ℝ := fun _ => τ
  let z : Fin 1 → ℝ := fun _ => 1
  have hFiniteF : F x ≠ ⊤ ∧ F x ≠ ⊥ :=
    ⟨ne_of_lt (ERealFunction.mem_scalarEffectiveDomain.mp hDomF),
      hproperF.2.2 _ (Set.mem_univ _)⟩
  have hGx := EReal.coe_toReal (ne_of_lt (ERealFunction.mem_scalarEffectiveDomain.mp hDomG))
    (hproperG.2.2 x (Set.mem_univ _))
  have hGz := EReal.coe_toReal (ne_of_lt (ERealFunction.mem_scalarEffectiveDomain.mp hOneG))
    (hproperG.2.2 z (Set.mem_univ _))
  let secant := ((G z).toReal - (G x).toReal) / (1 - τ)
  let η := max ξ secant + 1
  have hξη : ξ ≤ η := by
    dsimp [η]
    linarith [le_max_left ξ secant]
  have hsecant : secant < η := by
    dsimp [η]
    linarith [le_max_right ξ secant]
  obtain ⟨_, hhom, _, hzero, _⟩ :=
    convex_directionalDerivative_monotone_exists_and_sublinear F hproperF.1 x hFiniteF
  have hSlopeF : dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => η) ∈
      subgradientInequalitySet F x := by
    apply (mem_coordinateSubdiff_iff F hproperF.1 x hFiniteF _).mpr
    intro y
    rcases lt_trichotomy (y 0) 0 with hneg | hz0 | hpos
    · have hy : y = (-(y 0)) • (fun _ : Fin 1 => (-1 : ℝ)) := by
        ext i
        fin_cases i
        simp
      have hscale := neg_pos.mpr hneg
      have hbound : ((-η : ℝ) : EReal) ≤
          upperDirectionalDerivativeAt F x (fun _ : Fin 1 => -1) :=
        (EReal.coe_le_coe_iff.mpr (neg_le_neg hξη)).trans hStart
      have hmul := mul_le_mul_of_nonneg_left hbound
        (EReal.coe_nonneg.mpr hscale.le)
      have hdot : dotProduct y (fun _ : Fin 1 => η) = (-(y 0)) * (-η) := by
        simp [dotProduct]
      have hderiv :
          upperDirectionalDerivativeAt F x y =
            (-(y 0)) • upperDirectionalDerivativeAt F x (fun _ : Fin 1 => -1) :=
        (congrArg (upperDirectionalDerivativeAt F x) hy).trans (hhom _ _ hscale)
      rw [hdot, hderiv, EReal.real_smul_def, EReal.coe_mul]
      exact hmul
    · have hy : y = 0 := by
        ext i
        fin_cases i
        exact hz0
      simp [hy, hzero]
    · have hy : y = (y 0) • (fun _ : Fin 1 => (1 : ℝ)) := by
        ext i
        fin_cases i
        simp
      have hderiv : upperDirectionalDerivativeAt F x y = ⊤ := by
        calc
          _ = upperDirectionalDerivativeAt F x ((y 0) • (fun _ : Fin 1 => (1 : ℝ))) :=
            congrArg (upperDirectionalDerivativeAt F x) hy
          _ = ⊤ := by
            rw [hhom _ _ hpos, hRight, EReal.real_smul_def, EReal.coe_mul_top_of_pos hpos]
      exact hderiv ▸ le_top
  have hSlopeG : dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => η) ∈
      subgradientInequalitySet G x := hsubset hSlopeF
  have h := (mem_subgradientInequalitySet.mp hSlopeG) z
  have hdot : dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => η) (z - x) =
      η * (1 - τ) := by
    simp [dotProductEquiv, dotProduct, x, z, Pi.sub_apply]
  rw [hdot, ← hGx, ← hGz, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  apply (not_lt_of_ge ?_) hsecant
  exact (le_div_iff₀ (sub_pos.mpr hτ)).2 (le_sub_iff_add_le.mpr (by linarith))

/-- At the normalized origin, an unbounded right derivative and a nonempty supporting-slope set
are incompatible with inclusion into the slopes of a potential finite at one. -/
private theorem scalar_cutoff_zero_contradiction
    (F G : (Fin 1 → ℝ) → EReal)
    (_hclosedF : ERealFunction.ClosedConvexFunction F)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) F)
    (_hclosedG : ERealFunction.ClosedConvexFunction G)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin 1 → ℝ)) G)
    (hF0 : F (fun _ : Fin 1 => 0) = 0)
    (hG0 : G (fun _ : Fin 1 => 0) = 0)
    (hLineSubset :
      ∀ t : ℝ,
        {ξ : ℝ |
          dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈ subgradientInequalitySet F (fun _ : Fin 1 => t)} ⊆
          {ξ : ℝ |
            dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈ subgradientInequalitySet G (fun _ : Fin 1 => t)})
    (hSub0F : Set.Nonempty (subgradientInequalitySet F (fun _ : Fin 1 => 0)))
    (hRightF0 : ERealFunction.rightDerivativeExtension F 0 = (⊤ : EReal))
    (h1DomG : (1 : ℝ) ∈ ERealFunction.scalarEffectiveDomain G) :
    False := by
  have hFiniteF := finiteAt_of_subdiff_nonempty F hproperF _ hSub0F
  have hDomF : (0 : ℝ) ∈ ERealFunction.scalarEffectiveDomain F :=
    ERealFunction.mem_scalarEffectiveDomain.mpr (by simp [hF0])
  obtain ⟨p, hp⟩ := hSub0F
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℝ (Fin 1)).surjective p
  have hv : (fun _ : Fin 1 => v 0) = v := by
    ext i
    fin_cases i
    rfl
  rw [← hv] at hp
  have hLeft := (mem_coordinateSubdiff_iff F hproperF.1 _ hFiniteF _).mp hp
    (fun _ : Fin 1 => -1)
  have hStart : ((-(v 0) : ℝ) : EReal) ≤
      upperDirectionalDerivativeAt F (fun _ : Fin 1 => 0) (fun _ : Fin 1 => -1) := by
    simpa [dotProduct] using hLeft
  exact scalar_cutoff_contradiction F G hproperF hproperG hDomF
    (ERealFunction.mem_scalarEffectiveDomain.mpr (by simp [hG0])) h1DomG
    zero_lt_one (hLineSubset 0) hStart
    ((ERealFunction.rightDerivativeExtension_of_mem hDomF).symm.trans hRightF0)

/-- An off-domain target has value `⊤` for the second potential when the normalized supporting
slopes of the first are contained in those of the second at every point. -/
private theorem value_eq_top_of_subgradients_subset_off_domain
    {n : ℕ} (f g : (Fin n → ℝ) → EReal) (x0 y : Fin n → ℝ)
    (hx0FiniteF : f x0 ≠ (⊤ : EReal) ∧ f x0 ≠ (⊥ : EReal))
    (hx0FiniteG : g x0 ≠ (⊤ : EReal) ∧ g x0 ≠ (⊥ : EReal))
    (hyOffF : y ∉ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    (hclosedF : ERealFunction.ClosedConvexFunction f)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hclosedG : ERealFunction.ClosedConvexFunction g)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hx0ri : x0 ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f))
    (hTranslatedSubset : ∀ z : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹'
          subgradientInequalitySet (translatedDifferenceFunctionAt f x0) z) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹'
          subgradientInequalitySet (translatedDifferenceFunctionAt g x0) z)) :
    g y = (⊤ : EReal) := by
  classical
  let A : (Fin 1 → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun s => (s 0) • (y - x0)
      map_add' := by
        intro s t
        simp [add_smul]
      map_smul' := by
        intro r s
        simp [smul_smul] }
  let F : (Fin 1 → ℝ) → EReal := fun s => translatedDifferenceFunctionAt f x0 (A s)
  let G : (Fin 1 → ℝ) → EReal := fun s => translatedDifferenceFunctionAt g x0 (A s)
  have hLineSubset :
      ∀ t : ℝ,
        {ξ : ℝ |
          dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈ subgradientInequalitySet F (fun _ : Fin 1 => t)} ⊆
          {ξ : ℝ |
            dotProductEquiv ℝ (Fin 1) (fun _ : Fin 1 => ξ) ∈ subgradientInequalitySet G (fun _ : Fin 1 => t)} := by
    -- Pull scalar subgradients back to the translated ambient fibers and re-push them after
    -- applying the given translated primal-fiber inclusion.
    exact ERealConvex.translatedLine_subgradients_subset
      f g x0 A hx0FiniteF hx0FiniteG hproperF hproperG hx0ri hTranslatedSubset
  rcases
      ERealConvex.translatedLine_closedProper_zero
        f x0 A hclosedF hproperF hx0FiniteF with
    ⟨hclosedLineF, hproperLineF, hF0⟩
  rcases
      ERealConvex.translatedLine_closedProper_zero
        g x0 A hclosedG hproperG hx0FiniteG with
    ⟨hclosedLineG, hproperLineG, hG0⟩
  have hA1 : A (fun _ : Fin 1 => 1) = y - x0 := by
    -- The scalar endpoint `1` lands exactly at the target difference vector.
    ext i
    simp [A]
  have hyTopF : f y = (⊤ : EReal) := by
    -- Leaving the effective domain forces the original function value to be `⊤`.
    by_contra hyNotTop
    have hyLtTop : f y < (⊤ : EReal) := (lt_top_iff_ne_top.2 hyNotTop)
    have hyEff : y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f := by
      simpa [effectiveDomain_eq] using
        (show y ∈ {u : Fin n → ℝ | u ∈ (Set.univ : Set (Fin n → ℝ)) ∧ f u < (⊤ : EReal)} from
          ⟨by simp, hyLtTop⟩)
    exact hyOffF hyEff
  have hF1Top : F (fun _ : Fin 1 => 1) = (⊤ : EReal) := by
    -- Evaluating the translated scalar restriction at `1` reaches the off-domain target `y`.
    rw [show F (fun _ : Fin 1 => 1) = translatedDifferenceFunctionAt f x0 (y - x0) by simp [F, hA1]]
    simpa [translatedDifferenceFunctionAt, hyTopF, sub_eq_add_neg, add_assoc, add_left_comm,
      add_comm]
      using (EReal.top_add_of_ne_bot (by simpa [EReal.neg_eq_bot_iff] using hx0FiniteF.1))
  have h1OffF : (1 : ℝ) ∉ ERealFunction.scalarEffectiveDomain F := by
    -- The endpoint is outside the scalar effective domain exactly because its value is `⊤`.
    intro h1Dom
    have h1NeTop : F (fun _ : Fin 1 => 1) ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin 1 → ℝ))) (f := F) h1Dom
    exact h1NeTop hF1Top
  by_cases h1DomG : (1 : ℝ) ∈ ERealFunction.scalarEffectiveDomain G
  · have hCutoffData :=
      ERealConvex.scalar_effectiveDomain_cutoff
        F G hproperLineF hproperLineG hF0 h1OffF hG0 h1DomG
    dsimp only at hCutoffData
    rcases hCutoffData with ⟨hTauNonneg, hTauLeOne, hInitialSegmentF, hTauDomG, hRightOfCutoff⟩
    let τ : ℝ := sSup (ERealFunction.scalarEffectiveDomain F ∩ Set.Icc (0 : ℝ) 1)
    by_cases hTauOne : τ = 1
    · have hDomFUnit :
        ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∈ ERealFunction.scalarEffectiveDomain F := by
        intro u hu
        -- When `τ = 1`, the cutoff package already says that all interior unit-segment points lie
        -- in the scalar effective domain of `F`.
        have huTau : u ∈ Set.Ioo (0 : ℝ) τ := by
          rw [hTauOne]
          exact hu
        exact hInitialSegmentF u huTau
      have hEqEndpoint :
          F (fun _ : Fin 1 => 1) = G (fun _ : Fin 1 => 1) :=
        ERealConvex.scalar_eq_one_of_subgradients_subset
          F G hclosedLineF hproperLineF hclosedLineG hproperLineG hF0 hG0 hDomFUnit hLineSubset
      have hG1NeTop :
          G (fun _ : Fin 1 => 1) ≠ (⊤ : EReal) :=
        mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin 1 → ℝ))) (f := G) h1DomG
      -- If the cutoff reaches `1`, closedness forces endpoint equality, contradicting that `F`
      -- already equals `⊤` there while `G` is still finite.
      exact False.elim (hG1NeTop (hEqEndpoint.symm.trans hF1Top))
    · have hTauLtOne : τ < 1 := lt_of_le_of_ne hTauLeOne hTauOne
      have hRightTauTop :
          ERealFunction.rightDerivativeExtension F τ = (⊤ : EReal) :=
        ERealConvex.scalar_rightDeriv_eq_top_of_rightExterior_tail
          F hclosedLineF hproperLineF hTauLtOne hRightOfCutoff
      by_cases hTauZero : τ = 0
      · have hSub0F :
          Set.Nonempty (subgradientInequalitySet F (fun _ : Fin 1 => 0)) :=
          translatedLine_subgradients_nonempty_at_zero
            f x0 A hx0FiniteF hproperF hx0ri
        -- When `τ = 0`, the contradiction comes from the scalar fiber at the anchor itself.
        exact
          False.elim
            (scalar_cutoff_zero_contradiction
              F G hclosedLineF hproperLineF hclosedLineG hproperLineG hF0 hG0 hLineSubset
              hSub0F (hTauZero ▸ hRightTauTop) h1DomG)
      · have hTauPos : 0 < τ := lt_of_le_of_ne hTauNonneg (by simpa [eq_comm] using hTauZero)
        have hEqInitialSegment :
            ∀ u ∈ Set.Ioo (0 : ℝ) τ, F (fun _ : Fin 1 => u) = G (fun _ : Fin 1 => u) :=
          ERealConvex.scalar_eqOn_Ioo_of_subgradients_subset_at_cutoff
            F G hclosedLineF hproperLineF hclosedLineG hproperLineG
            hTauNonneg hTauLeOne hF0 hG0 hInitialSegmentF hTauDomG hLineSubset
        have hEqTau :
            F (fun _ : Fin 1 => τ) = G (fun _ : Fin 1 => τ) :=
          ERealConvex.scalar_eq_at_cutoff_of_eqOn_Ioo
            F G hclosedLineF hproperLineF hclosedLineG hproperLineG hTauPos hF0 hG0
            hEqInitialSegment
        have hTauDomF : τ ∈ ERealFunction.scalarEffectiveDomain F := by
          rw [ERealFunction.mem_scalarEffectiveDomain, hEqTau]
          exact ERealFunction.mem_scalarEffectiveDomain.mp hTauDomG
        have h0DomG : (0 : ℝ) ∈ ERealFunction.scalarEffectiveDomain G := by
          rw [ERealFunction.mem_scalarEffectiveDomain, show G (fun _ : Fin 1 => 0) = 0 from hG0]
          exact EReal.coe_lt_top 0
        have hDomGUnit : Set.Ioo (0 : ℝ) 1 ⊆ ERealFunction.scalarEffectiveDomain G :=
          fun _ hu => (scalarEffectiveDomain_convex G hproperLineG.1).ordConnected.out
            h0DomG h1DomG ⟨hu.1.le, hu.2.le⟩
        let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) :=
          (ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := ℝ) (M := ℝ)).symm
        have he : (fun t : ℝ => e t) = (fun t : ℝ => fun _ : Fin 1 => t) := by
          ext t i
          simp [e]
        have hTauInteriorG : (fun _ : Fin 1 => τ) ∈ interior (effectiveDomain Set.univ G) := by
          have h : τ ∈ interior (e.toHomeomorph ⁻¹' effectiveDomain Set.univ G) := by
            change τ ∈ interior ((fun t : ℝ => e t) ⁻¹' effectiveDomain Set.univ G)
            rw [he, mem_interior_iff_mem_nhds]
            exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hTauPos, hTauLtOne⟩) hDomGUnit
          rw [← e.toHomeomorph.preimage_interior] at h
          change e τ ∈ interior (effectiveDomain Set.univ G) at h
          rw [← congrFun he τ]
          exact h
        let x : Fin 1 → ℝ := fun _ => τ
        let d : Fin 1 → ℝ := fun _ => -1
        have hFiniteF : F x ≠ ⊤ ∧ F x ≠ ⊥ :=
          ⟨ne_of_lt (ERealFunction.mem_scalarEffectiveDomain.mp hTauDomF),
            hproperLineF.2.2 _ (Set.mem_univ _)⟩
        have hFiniteG : G x ≠ ⊤ ∧ G x ≠ ⊥ :=
          ⟨ne_of_lt (ERealFunction.mem_scalarEffectiveDomain.mp hTauDomG),
            hproperLineG.2.2 _ (Set.mem_univ _)⟩
        -- The negative-direction quotients agree on a right neighborhood of step zero.
        have hQuot : directionalDifferenceQuotientAt F x d =ᶠ[𝓝[>] (0 : ℝ)]
            directionalDifferenceQuotientAt G x d := by
          filter_upwards [Ioo_mem_nhdsGT hTauPos] with t ht
          have hstep : x + t • d = (fun _ : Fin 1 => τ - t) := by
            ext i
            simp [x, d, sub_eq_add_neg]
          rw [directionalDifferenceQuotientAt, directionalDifferenceQuotientAt, hstep,
            hEqInitialSegment (τ - t) ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩]
          change (G (fun _ : Fin 1 => τ - t) - F x) / (t : EReal) =
            (G (fun _ : Fin 1 => τ - t) - G x) / (t : EReal)
          rw [show F x = G x from hEqTau]
        have hLimitF := ((convex_directionalDerivative_monotone_exists_and_sublinear
          F hproperLineF.1 x hFiniteF).1 d).2.1
        have hLimitG := ((convex_directionalDerivative_monotone_exists_and_sublinear
          G hproperLineG.1 x hFiniteG).1 d).2.1
        have hDerivEq : upperDirectionalDerivativeAt F x d = upperDirectionalDerivativeAt G x d :=
          tendsto_nhds_unique (hLimitF.congr' hQuot) hLimitG
        obtain ⟨p, hp⟩ := ((subdifferential_domain_spec G hproperLineG x).2.2.1.mpr
          hTauInteriorG).1
        obtain ⟨v, rfl⟩ := (dotProductEquiv ℝ (Fin 1)).surjective p
        have hv : (fun _ : Fin 1 => v 0) = v := by
          ext i
          fin_cases i
          rfl
        rw [← hv] at hp
        have hLeft := (mem_coordinateSubdiff_iff G hproperLineG.1 x hFiniteG _).mp hp d
        have hStart : ((-(v 0) : ℝ) : EReal) ≤ upperDirectionalDerivativeAt F x d := by
          rw [hDerivEq]
          simpa [d, dotProduct] using hLeft
        exact False.elim (scalar_cutoff_contradiction F G hproperLineF hproperLineG
          hTauDomF hTauDomG h1DomG hTauLtOne (hLineSubset τ) hStart
          ((ERealFunction.rightDerivativeExtension_of_mem hTauDomF).symm.trans hRightTauTop))
  · have hG1Top : G (fun _ : Fin 1 => 1) = (⊤ : EReal) :=
      ERealConvex.scalar_eq_top_of_not_mem_effectiveDomain G h1DomG
    -- If `1` is already outside the scalar effective domain of `G`, the translated endpoint value
    -- is `⊤`, so the original target value `g y` must also be `⊤`.
    by_contra hyNotTopG
    have hnegBaseTop : (-g x0) ≠ (⊤ : EReal) := by
      simpa [EReal.neg_eq_top_iff] using hx0FiniteG.2
    have hG1NeTop : G (fun _ : Fin 1 => 1) ≠ (⊤ : EReal) := by
      rw [show G (fun _ : Fin 1 => 1) = translatedDifferenceFunctionAt g x0 (y - x0) by simp [G, hA1]]
      simpa [translatedDifferenceFunctionAt, hyNotTopG, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm] using (EReal.add_ne_top hyNotTopG hnegBaseTop)
    exact hG1NeTop hG1Top

/-- If the coordinate subdifferential fibers of one closed proper convex potential are contained
in those of another at every point, the second potential equals the first plus a real constant. -/
theorem exists_addReal_of_subgradients_subset
    {n : ℕ} (f g : (Fin n → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction f)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hclosedG : ERealFunction.ClosedConvexFunction g)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hsubset : ∀ x : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x)) :
    ∃ α : ℝ, ∀ x : Fin n → ℝ,
      g x = f x + ((α : ℝ) : EReal) := by
  classical
  have hdomConv : Convex ℝ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hproperF.1
  have hri : (euclideanRelativeInterior_fin n (effectiveDomain Set.univ f)).Nonempty := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact Set.Nonempty.intrinsicInterior hdomConv (properConvexFunctionOn_effectiveDomain_nonempty hproperF)
  obtain ⟨x0, hx0ri⟩ := hri
  have hx0Sub : Set.Nonempty (subgradientInequalitySet f x0) := by
    -- The anchor has a nonempty subdifferential.
    exact
      (ERealConvex.subdifferential_domain_spec
        f hproperF x0).2.1 hx0ri |>.1
  obtain ⟨x0Dual, hx0Dual⟩ := hx0Sub
  let x0Star : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm x0Dual
  have hx0StarF : x0Star ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x0) := by
    -- Rewrite the dual witness in Euclidean coordinates before applying the inclusion hypothesis.
    simpa [x0Star] using hx0Dual
  have hx0StarG : x0Star ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x0) :=
    hsubset x0 hx0StarF
  obtain ⟨α, hα0⟩ :=
    ERealConvex.exists_addReal_of_commonSubgradient
      f g hproperF hproperG hx0StarF hx0StarG
  have hx0FiniteF :=
    finiteAt_of_subdiff_nonempty f hproperF x0 ⟨x0Dual, hx0Dual⟩
  have hx0SubG : Set.Nonempty (subgradientInequalitySet g x0) := by
    exact ⟨dotProductEquiv ℝ (Fin n) x0Star, hx0StarG⟩
  have hx0FiniteG :=
    finiteAt_of_subdiff_nonempty g hproperG x0 hx0SubG
  have hTranslatedSubset :=
    ERealConvex.translatedDifference_subgradients_subset
      f g x0 hx0FiniteF hx0FiniteG hsubset
  refine ⟨α, ?_⟩
  intro y
  by_cases hyDomF : y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
  · -- On `dom f`, the translated line-restriction machinery globalizes the anchor constant from
    -- `x0` to the target point `y`.
    have hEndpoint :
        translatedDifferenceFunctionAt f x0 (y - x0) =
          translatedDifferenceFunctionAt g x0 (y - x0) :=
      ERealConvex.translatedDifference_eq_at_target_of_subgradients_subset
        f g x0 y hx0FiniteF hx0FiniteG hyDomF hclosedF hproperF hclosedG hproperG hx0ri
        hTranslatedSubset
    exact
      ERealConvex.eq_addReal_at_target_of_translatedDifference_eq
        f g x0 y α hx0FiniteF hEndpoint hα0
  · have hyTopF : f y = (⊤ : EReal) := by
      -- Leaving the effective domain forces the original value to be `⊤` on the universal set.
      by_contra hyNotTop
      have hyLtTop : f y < (⊤ : EReal) := (lt_top_iff_ne_top.2 hyNotTop)
      have hyEff : y ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f := by
        simpa [effectiveDomain_eq] using
          (show y ∈ {u : Fin n → ℝ | u ∈ (Set.univ : Set (Fin n → ℝ)) ∧ f u < (⊤ : EReal)} from
            ⟨by simp, hyLtTop⟩)
      exact hyDomF hyEff
    have hyTopG : g y = (⊤ : EReal) :=
      value_eq_top_of_subgradients_subset_off_domain
        f g x0 y hx0FiniteF hx0FiniteG hyDomF hclosedF hproperF hclosedG hproperG hx0ri
        hTranslatedSubset
    calc
      g y = (⊤ : EReal) := hyTopG
      _ = f y + ((α : ℝ) : EReal) := by rw [hyTopF]; simp

/-- Pointwise inclusion of the coordinate subdifferential fibers of closed proper convex potentials
forces pointwise equality. -/
theorem subgradients_eq_of_subset
    {n : ℕ} (f g : (Fin n → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction f)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hclosedG : ERealFunction.ClosedConvexFunction g)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hsubset : ∀ x : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ⊆
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x)) :
    ∀ x : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) =
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x) := by
  rcases
      exists_addReal_of_subgradients_subset
        f g hclosedF hproperF hclosedG hproperG hsubset with
    ⟨α, hα⟩
  -- After globalizing to `g = f + α`, constant-shift invariance identifies the fibers.
  exact ERealConvex.subgradients_eq_of_addReal hα

/-- Closed proper convex potentials with equal coordinate subdifferential fibers differ everywhere
by a real additive constant. -/
theorem exists_addReal_of_subgradients_eq
    {n : ℕ} (f g : (Fin n → ℝ) → EReal)
    (hclosedF : ERealFunction.ClosedConvexFunction f)
    (hproperF : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hclosedG : ERealFunction.ClosedConvexFunction g)
    (hproperG : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (hEq : ∀ x : Fin n → ℝ,
      ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) =
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x)) :
    ∃ α : ℝ, ∀ x : Fin n → ℝ,
      g x = f x + ((α : ℝ) : EReal) := by
  -- Reduce the equality case to the stronger one-sided globalization engine.
  exact
    exists_addReal_of_subgradients_subset
      f g hclosedF hproperF hclosedG hproperG (fun x => (hEq x).subset)

end ERealConvex
