/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Support

/-!
# Dimension for cycles on scheme fibers

For a locally finite type morphism and a point of its target,
`Scheme.Hom.fiberCycleDimension` gives an integer-valued dimension on points of the
scheme-theoretic fiber. It applies the relative dimension function to the fiber over
the spectrum of the target point's residue field with base dimension zero. The value
at a fiber point is the transcendence degree of its residue field over that base field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The dimension function on a scheme-theoretic fibre is relative dimension over
the residue field, with the zero dimension function on its spectrum. -/
noncomputable abbrev fiberCycleDimension {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (s : S) :
    f.fiber s → ℤ :=
  @Scheme.Hom.relativeDimensionFunction _ _ (f.fiberToSpecResidueField s)
    (inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField s)))) (fun _ ↦ 0)

namespace CyclesOnFibers

end CyclesOnFibers

end AlgebraicGeometry.Scheme.Hom
