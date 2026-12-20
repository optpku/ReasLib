/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Projection
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Truncation
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Truncated
public import ReasLib.AlgebraicTopology.SimplicialSet.StdSimplex
public import ReasLib.AlgebraicTopology.SimplicialSet.Truncated.StdSimplex
public import ReasLib.CategoryTheory.Functor.IndexedCoproduct.UliftYoneda

/-!
# Standard-simplex copowers

@stack 017F

This file specializes the category-generic `indexedCoprod.uliftYoneda` calculation to copowers
by standard simplices and records the canonical identification of a copower indexed by `Δ[0]`
with its constant factor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SimplexCategory.Truncated
open SSet.stdSimplex
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace HasCopowers

end HasCopowers

namespace copower

section StandardSimplex

namespace stdSimplex

variable (k : ℕ) (X : C)
variable [h : HasCopower (Δ[k] : SSet.{w}) ((const C).obj X)]

/-- Maps from the standard-simplex copower `Δ[k] × const X` are canonically equivalent to
maps from `X` into degree `k`.  This is the standard-simplex notation bridge to the
category-generic Yoneda-indexed coproduct equivalence. -/
@[stacks 017F "Lemma 14.13.4 (1)"]
noncomputable abbrev homEquiv (V : SimplicialObject C) :
    (copower (Δ[k] : SSet.{w}) ((const C).obj X) ⟶ V) ≃
      (X ⟶ V.obj (op (SimplexCategory.mk k))) :=
  @Functor.indexedCoprod.uliftYoneda.homEquiv
    _ _ _ _ (SimplexCategory.mk k) X h V

end stdSimplex

end StandardSimplex

section ZeroSimplex

namespace zeroSimplex

variable (X : C)

end zeroSimplex

end ZeroSimplex

end copower

namespace Truncated.copower

section StandardSimplex

namespace stdSimplex

variable {n k : ℕ} (hk : k ≤ n) (X : C)
variable [Truncated.HasCopower ((SSet.truncation n).obj (Δ[k] : SSet.{w}))
  ((Functor.const (SimplexCategory.Truncated n)ᵒᵖ).obj X)]

end stdSimplex

end StandardSimplex

end Truncated.copower

namespace copower

section TruncatedStandardSimplex

namespace truncation

namespace stdSimplex

variable {n k : ℕ} (hk : k ≤ n) (X : C)
variable [HasCopower (Δ[k] : SSet.{w}) ((const C).obj X)]

end stdSimplex

end truncation

end TruncatedStandardSimplex

end copower

end CategoryTheory.SimplicialObject
