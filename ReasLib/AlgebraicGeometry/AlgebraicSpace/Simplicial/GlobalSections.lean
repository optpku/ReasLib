/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleAugmentation

/-!
# Bounded-below derived global sections on spaces-étale sites

Global sections of abelian sheaves on `X_étale` are `Sheaf.Γ` for
`spacesEtaleTopology X`, using that `spacesEtaleSite.self X` is terminal.
The total spaces-étale site of a simplicial algebraic space has the same
topos-level owner. Bounded-below derived functors of these global-sections
functors are `RΓ(X_étale, -)` and `RΓ(U_étale, -)` on `D⁺`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open Functor
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
