/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cech.Cover

/-!
# Affine covers for crystalline Čech constructions

This module re-exports affine open covers of separated schemes over a closed
subscheme of an affine base, with a polynomial presentation of the section ring
on every cover member. The cover API gives the affine intersections indexed by
finite tuples of cover members.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Crystalline

universe u

namespace CechCrisCover

variable {A : Type u} [CommRing A] {C : Type u} [CommRing C] [Algebra A C]
variable {I : (Spec.{u} (.of A)).IdealSheafData}
variable (x₀ : Spec.{u} (.of C) ⟶ I.subscheme)
variable (hx₀ : Affine.structureMapCompatible I x₀)
variable {ι : Type u} (π : MvPolynomial ι A →ₐ[A] C)
variable (hπ : Function.Surjective π)

end CechCrisCover
