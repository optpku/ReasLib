/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Multiplication
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.BaseChange.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Iterated pullbacks and determinant comparisons

The two paths around a commutative square of schemes give canonically isomorphic
iterated pullbacks of a module on the common target. The isomorphism
`iteratedPullbackIso` combines the comparison isomorphisms for composition with
the equality of the two composites.

The module also makes available the base change constructions for exterior powers
of relative differentials and the pullback theory for determinants of perfect
complexes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

open PerfectDerived.TorNegOneZero.Determinant
open Scheme.Hom.NaiveCotangent.BaseChange

/-- The canonical comparison between the two iterated pullbacks around a commutative square. -/
noncomputable def iteratedPullbackIso
    {X' X Y' Y : Scheme.{u}}
    (b : Y' ⟶ Y) (f' : Y' ⟶ X') (f : Y ⟶ X) (a : X' ⟶ X)
    (sq : CommSq b f' f a) (M : X.Modules) :
    (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback f).obj M) ≅
      (Scheme.Modules.pullback f').obj ((Scheme.Modules.pullback a).obj M) :=
  (Scheme.Modules.pullbackComp b f).app M ≪≫
    (Scheme.Modules.pullbackCongr sq.w).app M ≪≫
      ((Scheme.Modules.pullbackComp f' a).app M).symm

end AlgebraicGeometry.Scheme.RelativeDifferentials
