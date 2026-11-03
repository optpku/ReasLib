/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.Completion
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.AdicCompletion.Basic

@[expose] public section
open CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme AlgebraicGeometry.RingedSpace
universe u
namespace AlgebraicGeometry.AffineAlgebraizationSetup
variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end AlgebraicGeometry.AffineAlgebraizationSetup
