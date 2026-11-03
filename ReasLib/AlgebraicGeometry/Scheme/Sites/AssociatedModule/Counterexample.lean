/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Properties
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.OverSections
public import ReasLib.CategoryTheory.Linear.PrincipalPower

/-!
# Counterexamples for associated-module functors on big sites

The explicit module `Coker(2 : 𝒪 ⟶ 𝒪)` on `Spec ℤ` witnesses failures of
exactness and internal-Hom preservation for big standard sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme.AssociatedModule

end AlgebraicGeometry.Scheme.AssociatedModule
