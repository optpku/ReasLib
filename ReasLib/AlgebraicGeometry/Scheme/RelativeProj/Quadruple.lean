/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Quadruple

/-!
# Positive-degree relative projective quadruples

A relative projective quadruple bundles a positive Veronese degree with the corresponding
fixed-degree quadruple. The fixed-degree payload retains the structure morphism, invertible
module, multiplicative homogeneous maps, and the degree-one epimorphism.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

namespace RelativeProjQuadruple

open RingedSpace.TensorPower

variable {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}

end RelativeProjQuadruple

end AlgebraicGeometry
