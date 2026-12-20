/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family

/-!
# Local cohomological dimension of an ideal

`Ideal.LocalCohomology.HasDimensionLE` says that a bound `d ≥ -1` works if the local
cohomology of the regular module, placed in degree zero, vanishes above `d`. The predicate
quantifies over right adjoints to the inclusion of derived modules with ideal-power torsion
cohomology. For a finitely generated ideal, `Ideal.LocalCohomology.dimension` is defined as
the infimum of these integer bounds.
-/

@[expose] public section

open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open CategoryTheory CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A]

/-- An integer `d ≥ -1` bounds the local cohomology of the regular `A`-module with
support in `I` if every right-adjoint presentation of local cohomology sends `A[0]`
to an object of `DerivedCategory.IsLE d`. -/
def HasDimensionLE (I : Ideal A) (d : ℤ) : Prop :=
  -1 ≤ d ∧
    ∀ (RΓ : DerivedCategory (ModuleCat A) ⥤
        DerivedCategory.IdealPowerTorsion I)
      (hRΓ : DerivedCategory.IdealPowerTorsion.inclusion I ⊣ RΓ),
      (RΓ.obj (ModuleCat.single0 (ModuleCat.of A A))).obj.IsLE d

/-- The local-cohomological dimension of a finitely generated ideal is its least
admissible integer bound. -/
noncomputable def dimension (I : Ideal A) (hI : I.FG) : ℤ :=
  sInf {d : ℤ | HasDimensionLE I d}

variable {B : Type u} [CommRing B]

end Ideal.LocalCohomology
