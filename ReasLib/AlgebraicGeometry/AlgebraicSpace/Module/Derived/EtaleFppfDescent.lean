/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.EtaleFppfComparison

/-!
# Canonical unbounded derived units along `ε_X` and `a_X`

An object `K` of `D_QCoh(𝒪_X)`, after the objectwise carrier lift to
`ModuleCat.{u + 1}`, has canonical maps
`Lπ_X^* K ⟶ Rε_{X,*}(La_X^* K)` and `K ⟶ Ra_{X,*}(La_X^* K)` in the
unbounded derived category of modules. The first is the derived `ε_X`-unit
at `Lπ_X^* K`, composed with `Rε_{X,*}` of the derived-pullback comparison
for `a_X = π_X ∘ ε_X`; the second is the derived `a_X`-unit.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Fppf
open RingedSite
open RingedSite.Hom
open scoped RingedSiteDerived

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AssociatedModule

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.AssociatedModule

end

end
