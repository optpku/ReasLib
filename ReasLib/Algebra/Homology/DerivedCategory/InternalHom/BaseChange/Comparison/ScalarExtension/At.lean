/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.At
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison.Natural
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Carrier-polymorphic scalar-extension facade for canonical RHom base change

This file specializes the carrier-polymorphic comparison to the canonical derived
extension-of-scalars functor.  The target module carrier has universe `max s v`, exactly as in
`ModuleCat.derivedExtensionOfScalars.{r, s, v}`.  The tensor comparison and coherent closed
comparisons remain explicit inputs. The existing derived-availability witness is retained
throughout the facade, so every comparison uses the caller's same derived functor.

@stack 08I4
-/

@[expose] public section

noncomputable section

universe r s v

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.At

variable {R : Type r} {S : Type s} [CommRing R] [CommRing S]
variable (σ : R →+* S)
variable [hasLeftDerived : (ModuleCat.extendScalarsToDerived.{r, s, v} σ).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso (ModuleCat.{v, r} R) (ComplexShape.up ℤ))]

/-- 08I4: The canonical carrier-polymorphic derived extension-of-scalars functor. -/
@[stacks 08I4 "carrier-polymorphic derived scalar-extension functor for canonical RHom"]
noncomputable abbrev functor :
    RHom.At.Derived.{r, v} (R := R) ⥤
      RHom.At.Derived.{s, max s v} (R := S) :=
  ModuleCat.derivedExtensionOfScalars.{r, s, v} σ (hasLeftDerived := hasLeftDerived)

/-- 08I4: The honest tensor-bifunctor comparison required by carrier-polymorphic scalar
extension. -/
@[stacks 08I4 "carrier-polymorphic tensor comparison input for derived scalar extension"]
noncomputable abbrev TensorComparison
    [MonoidalCategory (RHom.At.Derived.{r, v} (R := R))]
    [MonoidalCategory (RHom.At.Derived.{s, max s v} (R := S))] :=
  Functor.TensorComparison (functor σ)

section Comparison

variable [MonoidalCategory (RHom.At.Derived.{r, v} (R := R))]
variable [MonoidalCategory (RHom.At.Derived.{s, max s v} (R := S))]

end Comparison

end CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.At
