/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Quadruple
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Power

/-!
# Canonical changes of degree for relative projective quadruples

For `e = a * d`, keep the structure morphism, take the `a`th tensor power of
the line bundle, and restrict the graded map to the `e`th Veronese pieces.
The maps use the existing recursive tensor-power comparison, not a chosen
comparison isomorphism.
-/

@[expose] public section

open CategoryTheory Opposite SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeProjDegreeQuadruple

variable {S T : Scheme.{u}} {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf} {d : ℕ}

end AlgebraicGeometry.RelativeProjDegreeQuadruple

namespace AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.IsAssociatedToQuadruples

variable {S : Scheme.{u}} {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
variable {d e : ℕ} {F_d : Scheme.RelativeProjDegreeFunctor S 𝒜 d}
  {F_e : Scheme.RelativeProjDegreeFunctor S 𝒜 e}

end AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.IsAssociatedToQuadruples
