/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Dualizing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension

/-!
# Fiber dimensions and exceptional inverse image

This module re-exports the exceptional inverse image imports for dualizing
complexes and the stalks of cohomology sheaves. It also exposes local fiber
dimension, defined as the topological Krull dimension at the corresponding
point of the scheme-theoretic fiber, and the loci where this dimension is bounded above.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

namespace AlgebraicGeometry.Scheme.NewUpperShriekAssignment

variable {S : Scheme.{u}} [IsNoetherian S]
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
variable {H : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
variable {ωS : RingedSpace.ModuleDerived S.toRingedSpace} 

end AlgebraicGeometry.Scheme.NewUpperShriekAssignment
