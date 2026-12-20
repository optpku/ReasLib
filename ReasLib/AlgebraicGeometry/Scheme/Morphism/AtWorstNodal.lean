/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.FittingIdeal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.RingTheory.PowerSeries.Multicross

/-!
# At-worst-nodal morphisms

For a scheme morphism syntomic of relative dimension one, the first Fitting ideal
of the sheaf of relative differentials cuts out its relative singular subscheme.
`AtWorstNodal` requires this subscheme to be unramified over the base.
The theorem `atWorstNodal_iff` expresses the property as the conjunction of the
syntomic condition in relative dimension one and this unramifiedness condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry RelativeDerivation

universe u

namespace AlgebraicGeometry

/-- A scheme morphism is at worst nodal when it is syntomic of relative dimension one and
the singular subscheme cut out by the first Fitting ideal of its relative differentials is
unramified over the base. -/
class AtWorstNodal {X S : Scheme.{u}} (f : X ⟶ S) : Prop
    extends SyntomicOfRelativeDimension f 1 where
  /-- The first-Fitting singular subscheme is unramified over the base. -/
  singularUnramified :
    Unramified ((Scheme.fittingIdealSheaf (Ω[f.toShHom]) 1).subschemeι ≫ f)

/-- At-worst-nodality is equivalent to being syntomic of relative dimension one with
unramified first-Fitting singular subscheme. -/
theorem atWorstNodal_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    AtWorstNodal f ↔
      SyntomicOfRelativeDimension f 1 ∧
        Unramified ((Scheme.fittingIdealSheaf (Ω[f.toShHom]) 1).subschemeι ≫ f) := by
  constructor
  · intro h
    exact ⟨h.toSyntomicOfRelativeDimension, h.singularUnramified⟩
  · rintro ⟨h, hu⟩
    exact { toSyntomicOfRelativeDimension := h, singularUnramified := hu }

namespace AtWorstNodal

end AtWorstNodal

namespace SmoothOfRelativeDimension

end SmoothOfRelativeDimension
end AlgebraicGeometry
