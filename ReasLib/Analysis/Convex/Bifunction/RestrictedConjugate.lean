/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SimpleExtension
public import ReasLib.Analysis.Convex.Conjugate.Coordinate

/-!
# Fenchel conjugates of restricted sections

Taking the Fenchel conjugate in the second variable of a lower simple
extension gives a supremum of linear pairings minus kernel values over
the dual constraint set, for parameters in the parameter set. Outside
the parameter set the conjugate is constantly positive infinity. A
nonempty dual constraint set supplies a finite term in the supremum
and rules out negative infinity everywhere.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

@[expose] public section

open scoped Matrix

/-- The Fenchel conjugate of each section of the lower simple extension of a real kernel. -/
@[reducible] noncomputable def Bifunction.restrictedSectionConjugate
    {m n : ℕ}
    (C : Set (Fin m → ℝ))
    (D : Set (Fin n → ℝ))
    (K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun u x => ERealConvex.fenchelConjugate (lowerSimpleExtensionOfReal C D K u) x

/-- On the parameter set the restricted section conjugate is the supremum of the affine
differences over the dual constraint set. Off the parameter set it is top. -/
lemma Bifunction.restrictedSectionConjugate_apply
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (u : Fin m → ℝ)
    (x : Fin n → ℝ) :
    Bifunction.restrictedSectionConjugate C D K u x =
      @dite EReal (u ∈ C) (Classical.propDecidable _)
        (fun _ => sSup (Set.range fun xStar : D => ↑(x ⬝ᵥ ↑xStar - K u ↑xStar)))
        (fun _ => ⊤) := by
  classical
  -- Step 1: outside `C`, the lower simple extension section is constantly `⊥`, so its
  -- convex conjugate is constantly `⊤`.
  by_cases hu : u ∈ C
  · -- Step 2: on `C`, rewrite the lower simple extension section as the finite kernel on `D`
    -- and `⊤` outside, then invoke the restricted-supremum conjugate formula.
    have hMain :
        Bifunction.restrictedSectionConjugate C D K u x =
          sSup (Set.range fun xStar : D => ↑(x ⬝ᵥ ↑xStar - K u ↑xStar)) := by
      rw [Bifunction.restrictedSectionConjugate]
      have hFenchel :=
        _root_.fenchelConjugate_if_eq_sSup_image n
          (fun xStar : Fin n → ℝ => (↑(K u xStar) : EReal)) D x
      have hSection :
          lowerSimpleExtensionOfReal C D K u =
            fun xStar : Fin n → ℝ =>
              if xStar ∈ D then (↑(K u xStar) : EReal) else ⊤ := by
        funext xStar
        simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, hu, erealOfRealBifunction]
      have hFenchel' :
          ERealConvex.fenchelConjugate (lowerSimpleExtensionOfReal C D K u) x =
            sSup ((fun xStar : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - ↑(K u xStar)) '' D) := by
        simpa [hSection, dotProduct_comm] using hFenchel
      rw [hFenchel']
      have hRangeEq :
          (fun xStar : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal) - ↑(K u xStar)) '' D =
            Set.range fun xStar : D => ↑(x ⬝ᵥ ↑xStar - K u ↑xStar) := by
        ext y
        constructor
        · rintro ⟨xStar, hxStar, rfl⟩
          refine ⟨⟨xStar, hxStar⟩, ?_⟩
          exact (EReal.coe_sub (x ⬝ᵥ xStar) (K u xStar)).symm
        · rintro ⟨xStar, rfl⟩
          refine ⟨↑xStar, xStar.2, ?_⟩
          exact EReal.coe_sub (x ⬝ᵥ ↑xStar) (K u ↑xStar)
      rw [hRangeEq]
    simpa [hu] using hMain
  · -- Step 2: after unfolding the conjugate definition, the zero-vector term in the defining supremum
    -- is `⊤`, so the whole supremum collapses to `⊤`.
    have hMain : Bifunction.restrictedSectionConjugate C D K u x = ⊤ := by
      change ERealConvex.fenchelConjugate (lowerSimpleExtensionOfReal C D K u) x = ⊤
      rw [fenchelConjugate_eq_iSup]
      apply top_unique
      have hTerm :
          (((0 : Fin n → ℝ) ⬝ᵥ x : ℝ) : EReal) - lowerSimpleExtensionOfReal C D K u 0 = ⊤ := by
        simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, hu]
      calc
        (⊤ : EReal)
            = (((0 : Fin n → ℝ) ⬝ᵥ x : ℝ) : EReal) - lowerSimpleExtensionOfReal C D K u 0 :=
              hTerm.symm
        _ ≤
            iSup (fun xStar : Fin n → ℝ =>
              (((xStar ⬝ᵥ x : ℝ) : EReal) - lowerSimpleExtensionOfReal C D K u xStar)) := by
                exact
                  le_iSup
                    (fun xStar : Fin n → ℝ =>
                      (((xStar ⬝ᵥ x : ℝ) : EReal) - lowerSimpleExtensionOfReal C D K u xStar))
                    0
    simpa [hu] using hMain

/-- Off the parameter set, the restricted section conjugate is constantly top. -/
lemma Bifunction.restrictedSectionConjugate_eq_top_off_parameter
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {u : Fin m → ℝ}
    (hu : u ∉ C) :
    Bifunction.restrictedSectionConjugate C D K u = fun _ : Fin n → ℝ => (⊤ : EReal) := by
  -- Step 1: evaluate the explicit primal formula pointwise and collapse the off-domain branch.
  funext x
  have hFormula :=
    Bifunction.restrictedSectionConjugate_apply
      (C := C) (D := D) (K := K) u x
  simpa [hu] using hFormula

/-- If the dual constraint set is nonempty, the restricted section conjugate never takes bottom. -/
lemma Bifunction.restrictedSectionConjugate_ne_bot
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hD_nonempty : D.Nonempty) :
    ∀ u x, Bifunction.restrictedSectionConjugate C D K u x ≠ ⊥ := by
  intro u x
  -- Step 1: use the explicit primal formula to split into the on-domain and off-domain
  -- branches for the parameter `u`.
  by_cases hu : u ∈ C
  · have hFormula :=
      Bifunction.restrictedSectionConjugate_apply
        (C := C) (D := D) (K := K) u x
    have hFormula' :
        Bifunction.restrictedSectionConjugate C D K u x =
          sSup (Set.range fun xStar : D => ↑(x ⬝ᵥ ↑xStar - K u ↑xStar)) := by
      simpa [hu] using hFormula
    rw [hFormula']
    rcases hD_nonempty with ⟨xStar, hxStar⟩
    have hMem :
        (↑(x ⬝ᵥ xStar - K u xStar) : EReal) ∈
          Set.range (fun xStar : D => (↑(x ⬝ᵥ ↑xStar - K u ↑xStar) : EReal)) := by
      refine ⟨⟨xStar, hxStar⟩, ?_⟩
      rfl
    intro hBot
    have hLe : (↑(x ⬝ᵥ xStar - K u xStar) : EReal) ≤ (⊥ : EReal) := by
      rw [← hBot]
      exact le_sSup hMem
    exact not_le_of_gt (EReal.bot_lt_coe (x ⬝ᵥ xStar - K u xStar)) hLe
  · -- Step 2: off `C`, the new sectionwise helper shows the witness is constantly `⊤`.
    have hSection :=
      Bifunction.restrictedSectionConjugate_eq_top_off_parameter
        (C := C) (D := D) (K := K) hu
    have hFormula' : Bifunction.restrictedSectionConjugate C D K u x = ⊤ := by
      simpa using congrArg (fun g => g x) hSection
    rw [hFormula']
    exact top_ne_bot
