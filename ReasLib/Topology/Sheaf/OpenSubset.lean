/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Opens.Inclusion
public import ReasLib.Topology.Sheaves.Pullback.Composition
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.Topology.Sheaves.Abelian
public import ReasLib.Topology.Sheaves.Pullback.FreeAbelianYoneda
public import ReasLib.Topology.Opens.Subspace

/-!
# Restriction of sheaves to open subspaces

This module owns the coefficient-independent restriction of a sheaf to an open subspace, together
with the canonical comparison maps for nested open inclusions. Coefficient-specific modules may
add notation or structure on top of this API, but should reuse these maps directly.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace Topology
open TopologicalSpace.Opens
open TopCat.Opens.Subspace

noncomputable section

universe w v u

namespace TopCat.Sheaf.OpenSubset

variable {A : Type u} [Category.{w} A] {FA : A → A → Type v} {CA : A → Type w}
variable [∀ P Q, FunLike (FA P Q) (CA P) (CA Q)] [ConcreteCategory.{w} A FA]
variable [HasColimits A] [HasLimits A]
variable [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {X : TopCat.{w}}

/-- The restriction of an `A`-valued sheaf to an open subset, regarded as a sheaf on the
corresponding open subspace. -/
abbrev restrict (𝓕 : TopCat.Sheaf A X) (U : Opens X) :
    TopCat.Sheaf A (space U) :=
  (TopCat.Sheaf.pullback A (inclusion U)).obj 𝓕

/-- Comparison with the canonical open-embedding restriction.  The latter is the common
restriction model used by the open-cover API; `restrict` is retained as a thin compatibility
specialization of the concrete sheaf pullback API. -/
noncomputable def restrictIsoSheafPullback (𝓕 : TopCat.Sheaf A X) (U : Opens X) :
    restrict 𝓕 U ≅ (U.isOpenEmbedding.sheafPullback A).obj 𝓕 :=
  (U.isOpenEmbedding.sheafPullbackIso A).app 𝓕

namespace Restriction

end Restriction

end TopCat.Sheaf.OpenSubset
