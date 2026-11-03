/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Differentials.Affine
public import ReasLib.AlgebraicGeometry.Crystalline.SmoothLift.Object
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Calculus

@[expose] public section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline
universe u
namespace AlgebraicGeometry.Scheme.Crystalline.SmoothLift.Differentials

variable {A : Type u} [CommRing A] {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) [Smooth f]
variable (I : (Spec (.of A)).IdealSheafData)
variable (hI : Scheme.Crystalline.Affine.idealCompatible IA I) (U : Y.affineOpens)

end AlgebraicGeometry.Scheme.Crystalline.SmoothLift.Differentials
