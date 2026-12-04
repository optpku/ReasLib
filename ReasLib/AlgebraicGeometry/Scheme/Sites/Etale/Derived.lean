/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Abelian
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived

/-!
# Unbounded derived categories of abelian étale sheaves

This module brings together the derived category of abelian sheaves and the
inverse and direct image functors on the small étale site. It re-exports the
construction of unbounded derived adjunctions with an exact left adjoint,
together with the comparison isomorphisms for composition and homology of
derived functors induced by exact functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Derived

variable {A B C : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.Derived

end
