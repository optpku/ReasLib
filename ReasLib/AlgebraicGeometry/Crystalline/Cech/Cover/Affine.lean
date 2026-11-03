/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cech.Cover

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
