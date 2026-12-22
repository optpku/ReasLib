/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Rees
public import ReasLib.RingTheory.MvPolynomial.GradedModule
public import ReasLib.RingTheory.ReesAlgebra.Grading.PowerInclusion
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.Data.Finsupp.Multiset

/-!
# Graded polynomial module sheaves

For a sheaf of modules `M` on a scheme, this file defines the graded polynomial
module sheaf with coefficients in `M`. Its degree-`n` piece is a coproduct of
copies of `M`, one for each multiset of size `n` on the set of variables, or
equivalently one for each monomial of total degree `n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped BigOperators

universe u

namespace AlgebraicGeometry.Scheme.Modules.FormalReesModule

/-- The standard graded polynomial-module sheaf on `r` variables with coefficient sheaf `M`. -/
noncomputable abbrev polynomial {X : Scheme.{u}} (r : ℕ) (M : X.Modules) :
    GradedObject ℕ X.Modules :=
  fun n ↦ ∐ fun _ : Sym (Fin r) n ↦ M

end AlgebraicGeometry.Scheme.Modules.FormalReesModule

open AlgebraicGeometry.Scheme.CoherentFormalModules
open AlgebraicGeometry.Scheme.Modules

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end Ideal.LocalCohomology
