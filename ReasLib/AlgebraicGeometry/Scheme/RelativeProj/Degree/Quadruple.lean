/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Graded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Functor

/-!
# Fixed-degree relative projective quadruples

A fixed-degree quadruple consists of a morphism to the base, an invertible module on the source,
and a multiplicative family of maps from the corresponding Veronese pieces. This file also
records strict equivalence, pullback compatibility, and association with a degreewise relative
projective-spectrum functor.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)
variable (d : ℕ)

namespace RelativeProjDegreeQuadruple

open RingedSpace.TensorPower

end RelativeProjDegreeQuadruple

namespace Scheme.RelativeProjDegreeFunctor

namespace IsAssociatedToQuadruples

end IsAssociatedToQuadruples

end Scheme.RelativeProjDegreeFunctor

end AlgebraicGeometry
