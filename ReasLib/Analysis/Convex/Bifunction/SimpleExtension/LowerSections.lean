/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SimpleExtension
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic.Linarith
public import ReasLib.Topology.Semicontinuity.BallEnvelope.FixedPoint

/-!
# Sections of the lower simple extension

For a continuous concave-convex real kernel on a constraint product, a closed
convex second constraint set gives convex lower semicontinuous second sections
at parameters in the first set. Convexity of the first constraint set gives
concavity of every first section. Closedness of that set fixes the first
sections under the upper ball envelope, using continuity for sections indexed
by a point in the second constraint set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 37.
-/

@[expose] public section

/-- At a parameter in `C`, the lower simple extension has a Jensen-convex and lower
semicontinuous second section when `D` is closed and convex and the kernel is continuous
and concave-convex on the constraint product. -/
theorem Bifunction.lowerExtension_secondSection_convex_lsc
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hD_closed : IsClosed D)
    (hD_convex : Convex ℝ D)
    (hK_cont : ContinuousOn (fun p => K p.1 p.2) (C.prod D))
    (hK_concaveConvex : Bifunction.IsConcaveConvexOn C D (erealOfRealBifunction K))
    {u : Fin m → ℝ}
    (hu : u ∈ C) :
    ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) (lowerSimpleExtensionOfReal C D K u) ∧
      LowerSemicontinuous (lowerSimpleExtensionOfReal C D K u) := by
  constructor
  · -- Step 1: prove convexity directly from the convexity of the original section on `D`,
    -- splitting off the zero-coefficient cases when one endpoint lies outside `D`.
    intro x y _ _ a b ha hb hab _
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · have hxy : a • x + b • y ∈ D := hD_convex hx hy ha hb hab
        have hConvSection :
            (erealOfRealBifunction K) u (a • x + b • y) ≤
              (a : EReal) * (erealOfRealBifunction K) u x +
                (b : EReal) * (erealOfRealBifunction K) u y :=
          hK_concaveConvex.2 u hu hx hy ha hb hab hxy
        simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
          hu, hx, hy, hxy] using hConvSection
      · by_cases hb0 : b = 0
        · have ha1 : a = 1 := by linarith
          have hxy : a • x + b • y = x := by
            subst hb0
            simp [ha1]
          simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
            hu, hx, hy, hb0, ha1, hxy]
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hBotNe :
              ((a : EReal) * lowerSimpleExtensionOfReal C D K u x) ≠ (⊥ : EReal) := by
            rw [show lowerSimpleExtensionOfReal C D K u x = (↑(K u x) : EReal) by
              simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                hu, hx]]
            exact (EReal.mul_ne_bot _ _).2 (by constructor <;> constructor <;> simp [ha])
          have hRightTop :
              (a : EReal) * lowerSimpleExtensionOfReal C D K u x +
                  (b : EReal) * lowerSimpleExtensionOfReal C D K u y =
                (⊤ : EReal) := by
            rw [show (b : EReal) * lowerSimpleExtensionOfReal C D K u y = (⊤ : EReal) by
              rw [show lowerSimpleExtensionOfReal C D K u y = (⊤ : EReal) by
                simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                  hu, hy]]
              exact EReal.mul_top_of_pos (by exact_mod_cast hb_pos)]
            exact EReal.add_top_of_ne_bot hBotNe
          exact le_trans le_top (by simpa [hRightTop])
    · by_cases hy : y ∈ D
      · by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          have hxy : a • x + b • y = y := by
            subst ha0
            simp [hb1]
          simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
            hu, hx, hy, ha0, hb1, hxy]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hBotNe :
              ((b : EReal) * lowerSimpleExtensionOfReal C D K u y) ≠ (⊥ : EReal) := by
            rw [show lowerSimpleExtensionOfReal C D K u y = (↑(K u y) : EReal) by
              simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                hu, hy]]
            exact (EReal.mul_ne_bot _ _).2 (by constructor <;> constructor <;> simp [hb])
          have hRightTop :
              (a : EReal) * lowerSimpleExtensionOfReal C D K u x +
                  (b : EReal) * lowerSimpleExtensionOfReal C D K u y =
                (⊤ : EReal) := by
            rw [show (a : EReal) * lowerSimpleExtensionOfReal C D K u x = (⊤ : EReal) by
              rw [show lowerSimpleExtensionOfReal C D K u x = (⊤ : EReal) by
                simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                  hu, hx]]
              exact EReal.mul_top_of_pos (by exact_mod_cast ha_pos)]
            exact EReal.top_add_of_ne_bot hBotNe
          exact le_trans le_top (by simpa [hRightTop])
      · by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          have hxy : a • x + b • y = y := by
            subst ha0
            simp [hb1]
          simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
            hu, hx, hy, ha0, hb1, hxy]
        · by_cases hb0 : b = 0
          · have ha1 : a = 1 := by linarith
            have hxy : a • x + b • y = x := by
              subst hb0
              simp [ha1]
            simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
              hu, hx, hy, hb0, ha1, hxy]
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            have hRightTop :
                (a : EReal) * lowerSimpleExtensionOfReal C D K u x +
                    (b : EReal) * lowerSimpleExtensionOfReal C D K u y =
                  (⊤ : EReal) := by
              rw [show (a : EReal) * lowerSimpleExtensionOfReal C D K u x = (⊤ : EReal) by
                rw [show lowerSimpleExtensionOfReal C D K u x = (⊤ : EReal) by
                  simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                    hu, hx]]
                exact EReal.mul_top_of_pos (by exact_mod_cast ha_pos)]
              rw [show (b : EReal) * lowerSimpleExtensionOfReal C D K u y = (⊤ : EReal) by
                rw [show lowerSimpleExtensionOfReal C D K u y = (⊤ : EReal) by
                  simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                    hu, hy]]
                exact EReal.mul_top_of_pos (by exact_mod_cast hb_pos)]
              simp
            exact le_trans le_top (by simpa [hRightTop])
  · -- Step 2: identify every real sublevel with a closed image of the continuous frozen
    -- section restricted to the closed set `D`.
    refine (lowerSemicontinuous_iff_isClosed_real_sublevelSets
      (lowerSimpleExtensionOfReal C D K u)).2 ?_
    intro α
    let g : (Fin n → ℝ) → EReal := fun xStar => (↑(K u xStar) : EReal)
    let gD : D → EReal := fun xStar => g ↑xStar
    have hSectionContOn :
        ContinuousOn (fun xStar : Fin n → ℝ => K u xStar) D := by
      have hPairContOn : ContinuousOn (fun xStar : Fin n → ℝ => (u, xStar)) D :=
        (continuous_const.prodMk continuous_id).continuousOn
      have hMapsTo : Set.MapsTo (fun xStar : Fin n → ℝ => (u, xStar)) D (C.prod D) := by
        intro xStar hxStar
        exact ⟨hu, hxStar⟩
      exact hK_cont.comp hPairContOn hMapsTo
    have hContSubtype : Continuous gD := by
      rw [continuousOn_iff_continuous_domRestrict] at hSectionContOn
      exact continuous_coe_real_ereal.comp hSectionContOn
    have hClosedSubtype :
        IsClosed {xStar : D | gD xStar ≤ (α : EReal)} := by
      simpa [Set.preimage, gD, Set.mem_Iic] using
        (isClosed_Iic : IsClosed (Set.Iic (α : EReal))).preimage hContSubtype
    have hClosedImage :
        IsClosed (Subtype.val '' {xStar : D | gD xStar ≤ (α : EReal)} : Set (Fin n → ℝ)) :=
      hD_closed.isClosedMap_subtype_val _ hClosedSubtype
    have hSetEq :
        {xStar : Fin n → ℝ | lowerSimpleExtensionOfReal C D K u xStar ≤ (α : EReal)} =
          (Subtype.val '' {xStar : D | gD xStar ≤ (α : EReal)} : Set (Fin n → ℝ)) := by
      ext xStar
      constructor
      · intro hxStar
        have hxD : xStar ∈ D := by
          by_cases hxD : xStar ∈ D
          · exact hxD
          · have hTopLe :
              (⊤ : EReal) ≤ (α : EReal) := by
              simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                hu, hxD] using hxStar
            exact (not_top_le_coe α hTopLe).elim
        refine ⟨⟨xStar, hxD⟩, ?_⟩
        simpa [gD, g, lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
          hu, hxD] using hxStar
      · rintro ⟨xStar, hxStar, rfl⟩
        simpa [gD, g, lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
          hu, xStar.2] using hxStar
    change IsClosed {xStar | lowerSimpleExtensionOfReal C D K u xStar ≤ (α : EReal)}
    rw [hSetEq]
    exact hClosedImage

/-- The lower simple extension of a concave-convex real kernel has Jensen-concave first
sections when the parameter set is convex. On `D` these extend the original sections
by bottom, and off `D` they take top on `C` and bottom outside `C`. -/
theorem Bifunction.lowerExtension_firstSections_concave
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_convex : Convex ℝ C)
    (hK_concaveConvex : Bifunction.IsConcaveConvexOn C D (erealOfRealBifunction K)) :
    ∀ xStar : Fin n → ℝ,
      ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin m → ℝ))
        (fun u => lowerSimpleExtensionOfReal C D K u xStar) := by
  intro xStar
  by_cases hxStar : xStar ∈ D
  · -- Step 1: on `D`, the first-variable section is the original concave section on `C`
    -- and collapses to `⊥` off `C`, so only the zero-coefficient edge cases need splitting.
    intro u v _ _ a b ha hb hab _
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · have huv : a • u + b • v ∈ C := hC_convex hu hv ha hb hab
        have hConcSection :
            (a : EReal) * (erealOfRealBifunction K) u xStar +
                (b : EReal) * (erealOfRealBifunction K) v xStar ≤
              (erealOfRealBifunction K) (a • u + b • v) xStar :=
          hK_concaveConvex.1 xStar hxStar hu hv ha hb hab huv
        simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
          hu, hv, huv, hxStar] using hConcSection
      · by_cases hb0 : b = 0
        · have ha1 : a = 1 := by linarith
          have huv : a • u + b • v = u := by
            subst hb0
            simp [ha1]
          simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
            hu, hv, hxStar, hb0, ha1, huv]
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hLeftBot :
              (a : EReal) * lowerSimpleExtensionOfReal C D K u xStar +
                  (b : EReal) * lowerSimpleExtensionOfReal C D K v xStar =
                (⊥ : EReal) := by
            rw [show lowerSimpleExtensionOfReal C D K v xStar = (⊥ : EReal) by
              simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                hv, hxStar]]
            rw [EReal.mul_bot_of_pos (by exact_mod_cast hb_pos), EReal.add_bot]
          exact hLeftBot ▸ bot_le
    · by_cases hv : v ∈ C
      · by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          have huv : a • u + b • v = v := by
            subst ha0
            simp [hb1]
          simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
            hu, hv, hxStar, ha0, hb1, huv]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hLeftBot :
              (a : EReal) * lowerSimpleExtensionOfReal C D K u xStar +
                  (b : EReal) * lowerSimpleExtensionOfReal C D K v xStar =
                (⊥ : EReal) := by
            rw [show lowerSimpleExtensionOfReal C D K u xStar = (⊥ : EReal) by
              simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                hu, hxStar]]
            rw [EReal.mul_bot_of_pos (by exact_mod_cast ha_pos), EReal.bot_add]
          exact hLeftBot ▸ bot_le
      · by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          have huv : a • u + b • v = v := by
            subst ha0
            simp [hb1]
          simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
            hu, hv, hxStar, ha0, hb1, huv]
        · by_cases hb0 : b = 0
          · have ha1 : a = 1 := by linarith
            have huv : a • u + b • v = u := by
              subst hb0
              simp [ha1]
            simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
              hu, hv, hxStar, hb0, ha1, huv]
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hLeftBot :
                (a : EReal) * lowerSimpleExtensionOfReal C D K u xStar +
                    (b : EReal) * lowerSimpleExtensionOfReal C D K v xStar =
                  (⊥ : EReal) := by
              rw [show lowerSimpleExtensionOfReal C D K u xStar = (⊥ : EReal) by
                simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                  hu, hxStar]]
              rw [EReal.mul_bot_of_pos (by exact_mod_cast ha_pos), EReal.bot_add]
            exact hLeftBot ▸ bot_le
  · -- Step 2: off `D`, the section only takes the values `⊤` on `C` and `⊥` off `C`.
    intro u v _ _ a b ha hb hab _
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · have huv : a • u + b • v ∈ C := hC_convex hu hv ha hb hab
        simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
          hu, hv, huv, hxStar]
      · by_cases hb0 : b = 0
        · have ha1 : a = 1 := by linarith
          have huv : a • u + b • v = u := by
            subst hb0
            simp [ha1]
          simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
            hu, hv, hxStar, hb0, ha1, huv]
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          by_cases huv : a • u + b • v ∈ C
          · simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, hu, huv, hxStar]
          · have hLeftBot :
              (a : EReal) * lowerSimpleExtensionOfReal C D K u xStar +
                  (b : EReal) * lowerSimpleExtensionOfReal C D K v xStar =
                (⊥ : EReal) := by
              rw [show lowerSimpleExtensionOfReal C D K v xStar = (⊥ : EReal) by
                simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                  hv, hxStar]]
              rw [EReal.mul_bot_of_pos (by exact_mod_cast hb_pos), EReal.add_bot]
            rw [hLeftBot]
            simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, huv, hxStar]
    · by_cases hv : v ∈ C
      · by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          have huv : a • u + b • v = v := by
            subst ha0
            simp [hb1]
          simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
            hu, hv, hxStar, ha0, hb1, huv]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          by_cases huv : a • u + b • v ∈ C
          · simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, hv, huv, hxStar]
          · have hLeftBot :
              (a : EReal) * lowerSimpleExtensionOfReal C D K u xStar +
                  (b : EReal) * lowerSimpleExtensionOfReal C D K v xStar =
                (⊥ : EReal) := by
              rw [show lowerSimpleExtensionOfReal C D K u xStar = (⊥ : EReal) by
                simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                  hu, hxStar]]
              rw [EReal.mul_bot_of_pos (by exact_mod_cast ha_pos), EReal.bot_add]
            rw [hLeftBot]
            simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, huv, hxStar]
      · by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          have huv : a • u + b • v = v := by
            subst ha0
            simp [hb1]
          simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
            hu, hv, hxStar, ha0, hb1, huv]
        · by_cases hb0 : b = 0
          · have ha1 : a = 1 := by linarith
            have huv : a • u + b • v = u := by
              subst hb0
              simp [ha1]
            simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
              hu, hv, hxStar, hb0, ha1, huv]
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hLeftBot :
                (a : EReal) * lowerSimpleExtensionOfReal C D K u xStar +
                    (b : EReal) * lowerSimpleExtensionOfReal C D K v xStar =
                  (⊥ : EReal) := by
              rw [show lowerSimpleExtensionOfReal C D K u xStar = (⊥ : EReal) by
                simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
                  hu, hxStar]]
              rw [EReal.mul_bot_of_pos (by exact_mod_cast ha_pos), EReal.bot_add]
            exact hLeftBot ▸ bot_le

/-- Off the dual set, the lower simple extension takes top on `C` and bottom outside
`C`. These sections are fixed by the raw first-coordinate concave closure when `C`
is closed. The upper simple extension is constantly top on these sections, so the
closures can differ from it outside `C`. -/
theorem Bifunction.lowerExtension_firstClosure_eq_off_dual
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_closed : IsClosed C)
    {xStar : Fin n → ℝ}
    (hxStar : xStar ∉ D) :
    ∀ u : Fin m → ℝ,
      Bifunction.concaveClosureInFirst (lowerSimpleExtensionOfReal C D K) u xStar =
        lowerSimpleExtensionOfReal C D K u xStar := by
  have hUpper :
      UpperSemicontinuous (fun u : Fin m → ℝ => lowerSimpleExtensionOfReal C D K u xStar) := by
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun a => ?_
    by_cases ha : a = ⊥
    · simp [ha]
    have hSetEq :
        {u | a ≤ lowerSimpleExtensionOfReal C D K u xStar} = C := by
      ext u
      by_cases hu : u ∈ C <;>
        simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, hu, hxStar, ha]
    change IsClosed {u | a ≤ lowerSimpleExtensionOfReal C D K u xStar}
    rw [hSetEq]
    exact hC_closed
  intro u
  exact congrFun (ERealFunction.ballSupEnvelope_eq_self_of_upperSemicontinuous hUpper) u

/-- On the dual set, continuity on the constraint product and closedness of `C` make
the first section of the lower simple extension upper semicontinuous and hence fixed
by the raw first-coordinate concave closure. -/
theorem Bifunction.lowerExtension_firstClosure_eq_on_dual
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_closed : IsClosed C)
    (hK_cont : ContinuousOn (fun p => K p.1 p.2) (C.prod D))
    {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ D) :
    ∀ u : Fin m → ℝ,
      Bifunction.concaveClosureInFirst (lowerSimpleExtensionOfReal C D K) u xStar =
        lowerSimpleExtensionOfReal C D K u xStar := by
  have hUpper :
      UpperSemicontinuous (fun u : Fin m → ℝ => lowerSimpleExtensionOfReal C D K u xStar) := by
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun a => ?_
    by_cases ha : a = ⊥
    · simp [ha]
    let g : (Fin m → ℝ) → EReal := fun u => (↑(K u xStar) : EReal)
    let gC : C → EReal := fun u => g ↑u
    have hSectionContOn :
        ContinuousOn (fun u : Fin m → ℝ => K u xStar) C := by
      have hPairContOn : ContinuousOn (fun u : Fin m → ℝ => (u, xStar)) C :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hMapsTo : Set.MapsTo (fun u : Fin m → ℝ => (u, xStar)) C (C.prod D) := by
        intro u hu
        exact ⟨hu, hxStar⟩
      exact hK_cont.comp hPairContOn hMapsTo
    have hContSubtype : Continuous gC := by
      rw [continuousOn_iff_continuous_domRestrict] at hSectionContOn
      exact continuous_coe_real_ereal.comp hSectionContOn
    have hClosedSubtype :
        IsClosed {u : C | a ≤ gC u} := by
      simpa [Set.preimage, gC, Set.mem_Ici] using
        (isClosed_Ici : IsClosed (Set.Ici a)).preimage hContSubtype
    have hClosedImage :
        IsClosed (Subtype.val '' {u : C | a ≤ gC u} : Set (Fin m → ℝ)) :=
      hC_closed.isClosedMap_subtype_val _ hClosedSubtype
    have hSetEq :
        {u : Fin m → ℝ | a ≤ lowerSimpleExtensionOfReal C D K u xStar} =
          (Subtype.val '' {u : C | a ≤ gC u} : Set (Fin m → ℝ)) := by
      ext u
      constructor
      · intro hu
        have huC : u ∈ C := by
          by_cases huC : u ∈ C
          · exact huC
          · have hLeBot :
              a ≤ (⊥ : EReal) := by
              simpa [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension,
                erealOfRealBifunction, huC, hxStar] using hu
            exact (ha (le_bot_iff.mp hLeBot)).elim
        refine ⟨⟨u, huC⟩, ?_⟩
        simpa [gC, g, lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension,
          erealOfRealBifunction, huC, hxStar] using hu
      · rintro ⟨u, hu, rfl⟩
        simpa [gC, g, lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension,
          erealOfRealBifunction, u.2, hxStar] using hu
    change IsClosed {u | a ≤ lowerSimpleExtensionOfReal C D K u xStar}
    rw [hSetEq]
    exact hClosedImage
  intro u
  exact congrFun (ERealFunction.ballSupEnvelope_eq_self_of_upperSemicontinuous hUpper) u
