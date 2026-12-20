/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.TensorProduct.Finite
public import ReasLib.RingTheory.FittingIdeal.Basic

/-!
# Scalar presentations attached to differentials

For a module-valued homological complex `K`, a scalar `f`, and two degrees `i`, `j`, this file
owns the presentation map

`x ↦ (f • x, d i j x)`

and its quotient.  The construction is independent of a particular complex shape; chain and
cochain applications are specializations of this owner.  The associated Fitting ideal uses the
rank of the differential target and does not require the source term to be free.
@stack 0GST
-/

@[expose] public section

open CategoryTheory
open scoped FittingIdeal

noncomputable section

universe u v w

namespace HomologicalComplex.ScalarPresentation

variable {R : Type u} [CommRing R]
variable {ι : Type w} {c : ComplexShape ι}

/-- The scalar-differential presentation `x ↦ (f • x, d i j x)`. -/
@[stacks 0F7V "scalar-differential presentation map"]
abbrev map (f : R) (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι) :
    K.X i →ₗ[R] K.X i × K.X j :=
  LinearMap.prod (f • LinearMap.id) (K.d i j).hom

/-- The module presented by the scalar-differential map. -/
@[stacks 0F7V "scalar-differential presentation quotient"]
abbrev quotient (f : R) (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι) :=
  (K.X i × K.X j) ⧸ LinearMap.range (map f K i j)

/-- The canonical projection onto the scalar-differential presentation quotient. -/
def mkQ (f : R) (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι) :
    K.X i × K.X j →ₗ[R] quotient f K i j :=
  Submodule.mkQ (LinearMap.range (map f K i j))

/-- The determinantal ideal of a scalar-differential presentation, indexed by the finite-free
rank of the differential target. -/
@[stacks 0F7V "determinantal ideal of a scalar-differential presentation"]
def fittingIdeal (f : R) (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι)
    [Module.Finite R (K.X i)] [Module.Free R (K.X j)] [Module.Finite R (K.X j)] :
    Ideal R :=
  Fit[R]_(Module.finrank R (K.X j))(quotient f K i j)

/-- Berthelot-Ogus notation for the determinantal ideal of the scalar presentation in
consecutive cochain degrees.  It elaborates uniformly for both `ℕ`- and `ℤ`-indexed complexes. -/
scoped[BerthelotOgus] notation "I[" f "]_(" i ")(" K ")" =>
  HomologicalComplex.ScalarPresentation.fittingIdeal f K i (i + 1)

/-- The target automorphism which multiplies the first presentation coordinate by a unit and
fixes the differential coordinate. -/
abbrev unitTargetEquiv (u : Rˣ) (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι) :
    (ModuleCat.carrier (K.X i) × ModuleCat.carrier (K.X j)) ≃ₗ[R]
      (ModuleCat.carrier (K.X i) × ModuleCat.carrier (K.X j)) :=
  (LinearEquiv.smulOfUnit (R := R) (M := K.X i) u).prodCongr
    (LinearEquiv.refl R (K.X j))

/-- The component of a strict complex isomorphism as a linear equivalence. -/
abbrev componentEquiv {K L : HomologicalComplex (ModuleCat.{v} R) c}
    (e : K ≅ L) (i : ι) : K.X i ≃ₗ[R] L.X i :=
  ((HomologicalComplex.eval (ModuleCat.{v} R) c i).mapIso e).toLinearEquiv

/-- The product of two components of a strict complex isomorphism. -/
abbrev targetEquiv {K L : HomologicalComplex (ModuleCat.{v} R) c}
    (e : K ≅ L) (i j : ι) :
    (ModuleCat.carrier (K.X i) × ModuleCat.carrier (K.X j)) ≃ₗ[R]
      (ModuleCat.carrier (L.X i) × ModuleCat.carrier (L.X j)) :=
  (componentEquiv e i).prodCongr (componentEquiv e j)

end HomologicalComplex.ScalarPresentation
