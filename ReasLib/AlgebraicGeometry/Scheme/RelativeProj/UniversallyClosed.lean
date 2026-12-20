/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.QuasiCompact

/-!
# Universally closed relative projective spectra

This file formulates affine-chart integrality over degree zero and the resulting universal
closedness of a relative projective-spectrum morphism.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S X : Scheme.{u}} {p : X ⟶ S}

namespace RelativeProjPresentation

/-- A relative projective-spectrum presentation is integral over degree zero when the canonical
map from the base ring to the degree-zero ring is integral on every affine chart. -/
def IntegralDegreeZeroAlgebra (P : RelativeProjPresentation p) : Prop :=
  ∀ s : S, (P.affineChart s).affineAlgebra.baseToZero.hom.IsIntegral

namespace IntegralDegreeZeroAlgebra

end IntegralDegreeZeroAlgebra

end RelativeProjPresentation

end AlgebraicGeometry.Scheme.Hom
