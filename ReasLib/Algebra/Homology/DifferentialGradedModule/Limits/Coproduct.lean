/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Transport
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coproducts of Differential Graded Modules

This file constructs coproducts in the actual categories of left and right differential graded
modules.  The carrier in each degree is a direct sum, and the differential and action are induced
coordinatewise.  The injections and descent map expose the concrete direct-sum presentation;
the categorical coproduct instances are obtained only after this data and its universal property
have been assembled for each handedness.
-/

@[expose] public section

noncomputable section

universe u v w x z

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.DirectSum

/-- A direct-sum injection with the decidable equality on the index supplied explicitly. -/
def injectionWith {R : Type u} [CommRing R] {I : Type v}
    {X : I → Type w} [∀ j, AddCommMonoid (X j)] [∀ j, Module R (X j)]
    (j : I) [decidableEqI : DecidableEq I] : X j →ₗ[R] DirectSum I X :=
  DirectSum.lof R I X j

/-- Direct-sum descent with the decidable equality on the index supplied explicitly. -/
def descWith {R : Type u} [CommRing R] {I : Type v}
    {X : I → Type w} [∀ j, AddCommMonoid (X j)] [∀ j, Module R (X j)]
    {N : Type z} [AddCommMonoid N] [Module R N] (f : ∀ j, X j →ₗ[R] N)
    [decidableEqI : DecidableEq I] : DirectSum I X →ₗ[R] N :=
  DirectSum.toModule R I N f

/-- Transport between equal degrees commutes with taking a direct-sum coordinate. -/
theorem cast_apply {I : Type v} {X : ℤ → I → Type w} [∀ n j, AddCommMonoid (X n j)]
    {p q : ℤ} (h : p = q) (e : DirectSum I (X p) = DirectSum I (X q))
    (x : DirectSum I (X p)) (j : I) (ej : X p j = X q j) :
    (cast e x) j = cast ej (x j) := by
  subst q
  rfl

end DifferentialGradedModule.DirectSum

namespace LeftDifferentialGradedModule

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, x} R}

namespace Coproduct

variable {I : Type v} 

end Coproduct

namespace Coproduct

variable {I : Type v} 

end Coproduct

end LeftDifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, x} R}

namespace Coproduct

variable {I : Type v} 

end Coproduct

namespace Coproduct

variable {I : Type v} 

end Coproduct

end DifferentialGradedModule
