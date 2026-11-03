/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.RegularImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.RelativeDimensionLocus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection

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
