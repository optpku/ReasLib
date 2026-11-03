/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface.Cohomology

/-!
# Hypersurface construction and multiplication-restriction sequence

Typed checks expose the canonical mathematical owners to existing importers.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpace.Hypersurface

universe u

section

variable {A : Type u} [CommRing A] (n d : ℕ)
variable (F : MvPolynomial (Fin (n + 1)) A) (hF : F ∈ ProjectiveSpace.grading A n d)

#check
  (GradedAlgebra.Quotient.spanSingleton_isHomogeneous (ProjectiveSpace.grading A n) ⟨d, hF⟩ :
    (Ideal.span {F}).IsHomogeneous (ProjectiveSpace.grading A n))

#check
  (AlgebraicGeometry.ProjectiveSpace.Hypersurface.homogeneousIdeal n d F hF :
    HomogeneousIdeal (ProjectiveSpace.grading A n))

#check
  (AlgebraicGeometry.ProjectiveSpace.Hypersurface.quotientGrading n d F hF :
    ℕ → Submodule A (MvPolynomial (Fin (n + 1)) A ⧸ (homogeneousIdeal n d F hF).toIdeal))

#check
  (AlgebraicGeometry.ProjectiveSpace.Hypersurface.instGradedAlgebra n d F hF :
    GradedAlgebra (quotientGrading n d F hF))

#check (AlgebraicGeometry.ProjectiveSpace.Hypersurface.scheme n d F hF : Scheme)

#check
  (AlgebraicGeometry.ProjectiveSpace.Hypersurface.closedImmersion n d F hF :
    scheme n d F hF ⟶ ProjectiveSpace.scheme A n)

#check
  (AlgebraicGeometry.ProjectiveSpace.Hypersurface.hom n d F hF :
    scheme n d F hF ⟶ Spec (.of A))

#check
  (AlgebraicGeometry.ProjectiveSpace.Hypersurface.pushforwardStructure n d F hF :
    (ProjectiveSpace.scheme A n).Modules)

end
