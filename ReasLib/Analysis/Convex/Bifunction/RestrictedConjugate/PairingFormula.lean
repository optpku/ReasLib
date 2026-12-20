/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.RestrictedConjugate
public import ReasLib.Analysis.Convex.Bifunction.Domain
import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.Bifunction.SimpleExtension.LowerSections
public import ReasLib.Analysis.Convex.Bifunction.Domain.RestrictedFormula

/-!
# Pairings of restricted section conjugates

The restricted supremum formula determines the primal bifunction and confines
its parameter domain to the prescribed set. Its sections are fixed by the lower
ball envelope. For a continuous concave-convex kernel with a closed convex dual
constraint set, Fenchel biconjugacy recovers the lower simple extension on the
parameter set, including for an empty dual constraint set. Off the parameter
set, both pairing and extension are negative infinity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

@[expose] public section

open scoped Matrix

open scoped Classical in
/-- Two bifunctions satisfying the same restricted primal supremum formula coincide pointwise. -/
theorem Bifunction.eq_of_restrictedPrimalFormula
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {F G : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF :
      ∀ (u : Fin m → ℝ) (x : Fin n → ℝ),
        F u x =
          if u ∈ C then
            sSup (Set.range fun xStar : D => ↑(x ⬝ᵥ ↑xStar - K u ↑xStar))
          else ⊤)
    (hG :
      ∀ (u : Fin m → ℝ) (x : Fin n → ℝ),
        G u x =
          if u ∈ C then
            sSup (Set.range fun xStar : D => ↑(x ⬝ᵥ ↑xStar - K u ↑xStar))
          else ⊤) :
    F = G := by
  classical
  -- Step 1: the two displayed formulas are literally the same pointwise expression, so
  -- extensionality reduces uniqueness to transitivity of equality.
  funext u x
  exact (hF u x).trans (hG u x).symm

open scoped Classical in
/-- The restricted primal supremum formula forces the primal domain to lie in `C`, since
every section outside `C` is constantly top. -/
theorem Bifunction.primalDom_subset_of_restrictedPrimalFormula
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF :
      ∀ (u : Fin m → ℝ) (x : Fin n → ℝ),
        F u x =
          if u ∈ C then
            sSup (Set.range fun xStar : D => ↑(x ⬝ᵥ ↑xStar - K u ↑xStar))
          else ⊤) :
    Bifunction.primalDom F ⊆ C := by
  classical
  intro u huDom
  -- Step 1: a point outside `C` forces every value of the section `F u` to be `⊤`, so
  -- such a point cannot belong to the parameter domain.
  by_contra huNot
  rcases huDom with ⟨x, hx⟩
  have hValue : F u x = ⊤ := by
    simpa [huNot] using hF u x
  exact hx hValue

/-- The primal domain of the restricted section conjugate lies in the parameter set `C`. -/
theorem Bifunction.primalDom_restrictedSectionConjugate_subset
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} :
    Bifunction.primalDom (Bifunction.restrictedSectionConjugate C D K) ⊆ C := by
  intro u huDom
  by_contra hu
  obtain ⟨x, hx⟩ := huDom
  exact hx (congrFun (Bifunction.restrictedSectionConjugate_eq_top_off_parameter hu) x)

/-- Outside the parameter set, the Fenchel pairing of the restricted section conjugate and
the lower simple extension both take the value bottom. -/
theorem Bifunction.restrictedPairing_eq_lowerExtension_off_parameter
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {u : Fin m → ℝ}
    (hu : u ∉ C) :
    ∀ xStar : Fin n → ℝ,
      ERealConvex.fenchelConjugate (Bifunction.restrictedSectionConjugate C D K u) xStar =
        lowerSimpleExtensionOfReal C D K u xStar := by
  intro xStar
  -- Step 1: the domain-subset lemma shows that `u` lies outside the parameter domain of the
  -- canonical witness.
  have huOutside :
      u ∉ Bifunction.primalDom
        (Bifunction.restrictedSectionConjugate C D K) := by
    intro huDom
    exact
      hu
        (Bifunction.primalDom_restrictedSectionConjugate_subset
          (C := C) (D := D) (K := K) huDom)
  -- Step 2: off `dom F`, every primal pairing value is `⊥`, which matches the off-`C`
  -- value of the lower simple extension.
  calc
    ERealConvex.fenchelConjugate (Bifunction.restrictedSectionConjugate C D K u) xStar = ⊥ := by
      exact
        (Bifunction.primalCollapse_off_domain huOutside).2 xStar
    _ = lowerSimpleExtensionOfReal C D K u xStar := by
      simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, hu]

/-- Each restricted conjugate section is fixed by the lower ball envelope. Sections on `C`
are lower semicontinuous by Fenchel conjugacy, and sections off `C` are constantly top. -/
theorem Bifunction.restrictedSectionConjugate_eq_ballInfEnvelope
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hD_nonempty : D.Nonempty) :
    ∀ u : Fin m → ℝ,
      Bifunction.restrictedSectionConjugate C D K u =
        ERealFunction.ballInfEnvelope (Bifunction.restrictedSectionConjugate C D K u) := by
  intro u
  exact (ERealFunction.ballInfEnvelope_eq_self_of_lowerSemicontinuous
    (ERealConvex.isClosedConvex_fenchelConjugate (lowerSimpleExtensionOfReal C D K u)).2).symm

/-- When the dual constraint set is nonempty, each restricted conjugate section avoids bottom
and is fixed by the canonical convex function closure. -/
theorem Bifunction.convexClosure_restrictedSectionConjugate
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hD_nonempty : D.Nonempty) :
    ∀ (u : Fin m → ℝ) (x : Fin n → ℝ),
      convexFunctionClosure (Bifunction.restrictedSectionConjugate C D K u) x =
        Bifunction.restrictedSectionConjugate C D K u x := by
  intro u x
  exact congrFun (convexFunctionClosure_eq_of_closedConvexFunction
    (ERealConvex.isClosedConvex_fenchelConjugate (lowerSimpleExtensionOfReal C D K u))
    (Bifunction.restrictedSectionConjugate_ne_bot hD_nonempty u)) x

/-- For a continuous concave-convex real kernel with closed convex dual constraint set, the
Fenchel pairing of the restricted section conjugate recovers the lower simple extension.
On the parameter set this is biconjugacy, including when the dual constraint set is empty. -/
theorem Bifunction.restrictedPairing_eq_lowerExtension
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hD_closed : IsClosed D)
    (hD_convex : Convex ℝ D)
    (hK_cont : ContinuousOn (fun p => K p.1 p.2) (C.prod D))
    (hK_concaveConvex : Bifunction.IsConcaveConvexOn C D (erealOfRealBifunction K)) :
    ∀ u xStar,
      ERealConvex.fenchelConjugate (Bifunction.restrictedSectionConjugate C D K u) xStar =
        lowerSimpleExtensionOfReal C D K u xStar := by
  intro u xStar
  by_cases hu : u ∈ C
  · obtain ⟨hJensen, hLsc⟩ :=
      Bifunction.lowerExtension_secondSection_convex_lsc hD_closed hD_convex hK_cont
        hK_concaveConvex hu
    have hNoBot (y : Fin n → ℝ) : lowerSimpleExtensionOfReal C D K u y ≠ ⊥ := by
      by_cases hy : y ∈ D <;>
        simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, erealOfRealBifunction,
          hu, hy]
    have hConv : ConvexFunction (lowerSimpleExtensionOfReal C D K u) := by
      refine (convexFunctionOn_iff_segment_inequality convex_univ
        (fun y _ => hNoBot y)).2 ?_
      intro x hx y hy t ht0 ht1
      exact hJensen hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t) (Set.mem_univ _)
    change ERealConvex.fenchelConjugate
      (ERealConvex.fenchelConjugate (lowerSimpleExtensionOfReal C D K u)) xStar = _
    rw [ERealConvex.biconjugate_eq_convexFunctionClosure hConv,
      convexFunctionClosure_eq_of_no_bot hLsc hNoBot]
  · exact Bifunction.restrictedPairing_eq_lowerExtension_off_parameter hu xStar
