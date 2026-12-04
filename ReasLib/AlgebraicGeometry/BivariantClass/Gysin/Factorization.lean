/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.RegularImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.RelativeDimensionLocus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection

/-!
# Imports for Gysin factorizations

This module re-exports the Gysin regular-immersion module and the scheme modules
for smooth relative dimension loci and local complete intersections. The
regular-immersion module includes the open factor of an immersion over a base.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Gysin

open Scheme.Hom Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.BivariantClass.Gysin

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle Gysin

end AlgebraicGeometry.BivariantClass
