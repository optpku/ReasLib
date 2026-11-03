/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.RingTheory.DividedPowers.PadicBase
public import ReasLib.AlgebraicGeometry.Crystalline.SmoothLift.DividedPowers
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
open DividedPowers.PadicBase
universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Complete

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [IsAdicComplete (Ideal.span {(p : A)}) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable (hpI : IsNilpotent (Ideal.Quotient.mk IA (p : A)))
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) (e : ℕ)

variable (I : (Spec (.of A)).IdealSheafData) (hI : AlgebraicGeometry.Scheme.Crystalline.Affine.idealCompatible IA I)

end AlgebraicGeometry.Scheme.Crystalline.Complete
