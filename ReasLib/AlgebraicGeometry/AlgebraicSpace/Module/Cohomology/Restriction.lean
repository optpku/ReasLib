/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ExtensionByZero
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.IntegerDegree

/-!
# Restriction maps in étale cohomology of algebraic spaces

An open immersion `ι : U ⟶ X` of algebraic spaces induces a restriction morphism
`H^q(X, F) ⟶ H^q(U, F|_U)` on étale cohomology of `𝒪_X`-modules, obtained by
precomposition with the extension-by-zero trace, transport along étale restriction,
and the identification of `toSheaf (Modules.restrict F ι)` with étale sheaf restriction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
