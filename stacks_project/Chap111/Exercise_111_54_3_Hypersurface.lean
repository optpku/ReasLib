/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.PlaneCurve.Cohomology

/-!
# Plane-curve construction compatibility

Transparent dimension-two specializations retain the plane-curve construction API.
The quotient, closed immersion, and multiplication–restriction complex are supplied
by the canonical projective-hypersurface owners.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.PlaneCurve

variable {k : Type u} [Field k] (d : ℕ) (F : MvPolynomial (Fin 3) k)
  (hF : F ∈ ProjectiveSpace.grading k 2 d)

/-- The homogeneous principal ideal of a plane equation. -/
abbrev homogeneousIdeal := Hypersurface.homogeneousIdeal 2 d F hF

/-- The canonical quotient grading for a plane equation. -/
abbrev quotientGrading := Hypersurface.quotientGrading 2 d F hF

/-- The projective hypersurface of a plane equation. -/
abbrev scheme := Hypersurface.scheme 2 d F hF

/-- The canonical closed immersion of a plane hypersurface. -/
abbrev closedImmersion := Hypersurface.closedImmersion 2 d F hF

/-- The canonical structure morphism of a plane hypersurface. -/
abbrev hom := Hypersurface.hom 2 d F hF

end AlgebraicGeometry.ProjectiveSpace.PlaneCurve
