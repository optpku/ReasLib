/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Localization.SmallHom
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Small Hom types in a derived localization

This leaf records the reusable smallness interface for the localization of
cochain complexes at quasi-isomorphisms.  The primitive owner remains
`Localization.HasSmallLocalizedHom`; the declarations below only expose the
K-injective computation and its two transport layers.
-/

open CategoryTheory
open CategoryTheory.Localization
open ComplexShape

universe w v u

namespace CategoryTheory.DerivedCategory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/- The proof of this statement uses the standard localization model, but the
   public interface intentionally needs no chosen `HasDerivedCategory` instance. -/

end CategoryTheory.DerivedCategory
