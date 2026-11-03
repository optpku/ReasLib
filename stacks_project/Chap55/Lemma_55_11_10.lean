/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.GenusEquality

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.SpecialFiber

section

variable (R K : Type u) [hCommRing : CommRing R] [hDomain : IsDomain R]
  [hDVR : IsDiscreteValuationRing R]
variable [hField : Field K] [hAlgebra : Algebra R K] [hFractionRing : IsFractionRing R K]
variable (π : R) (hπ : Irreducible π)
variable (C : SchemeOverField K) [hCurve : Curve C] [hSmooth : Smooth C.hom]

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [hFlat : Flat f] [hFiniteType : Scheme.Hom.FiniteType f]
  [hProper : IsProper f] [hRegular : Scheme.Regular X]

variable (n : ℕ)
variable (components : Fin n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)))
variable (s : Spec ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R)) ⟶
  f.fiber (IsLocalRing.closedPoint R))
variable (h_section : s ≫ f.fiberToSpecResidueField (IsLocalRing.closedPoint R) = 𝟙 _)
variable (h_smooth : (f.fiberToSpecResidueField (IsLocalRing.closedPoint R)).SmoothAt
  (s (IsLocalRing.closedPoint
    ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R)))))

/- Lemma 55.11.10 -/

/- Lemma 55.11.10 (2) -/

/- Lemma 55.11.10 (3) -/

/- Lemma 55.11.10 (4) -/

/- Lemma 55.11.10 (5) -/

section

variable (j : Fin n)

-- Supply properness explicitly: instance search cannot recover the model from the
-- composite morphism of the component to the residue field.

/- Lemma 55.11.10 (6) -/

end

/- Lemma 55.11.10 (7) -/

/- Lemma 55.11.10 (8) -/

/- Lemma 55.11.10 (9) -/

end

end AlgebraicGeometry.Scheme.Hom.SpecialFiber
