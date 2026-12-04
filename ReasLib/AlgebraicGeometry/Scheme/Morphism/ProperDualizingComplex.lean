/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf

/-!
# Dimension index for proper duality over a field

For a morphism from a scheme to the spectrum of a field, `dimensionIndex` uses
the natural-number value of the source's topological Krull dimension. The construction
uses zero for the empty-space dimension. This index selects the cohomology degree used
for the dualizing module.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace ProperDualizingComplex

/-- The canonical Krull-dimension index used for the dualizing module. -/
def dimensionIndex
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) : ℕ :=
  ((topologicalKrullDim X).unbotD 0).toNat

/-- The dimension index is the natural-number realization of the topological Krull dimension,
with the standard empty-space fallback. -/
theorem dimensionIndex_def
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) :
    dimensionIndex f = ((topologicalKrullDim X).unbotD 0).toNat :=
  rfl

end ProperDualizingComplex
end AlgebraicGeometry.Scheme.DerivedQCoh
