/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Function-field adeles of a smooth projective curve

Local completions `K_v` and integers `O_v` at closed points of a geometrically
irreducible smooth projective curve, together with the restricted product
`A = Πʳ_v K_v` and the integral adeles `O = Π_v O_v`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open IsDedekindDomain Matrix
open scoped RestrictedProduct

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)

namespace adeleRing

end adeleRing

namespace integerAdeleRing

end integerAdeleRing

end AlgebraicGeometry.SchemeOverField
