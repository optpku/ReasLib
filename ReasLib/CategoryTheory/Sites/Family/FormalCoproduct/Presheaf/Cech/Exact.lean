/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.AlternatingCofaceMapComplex
public import ReasLib.CategoryTheory.Functor.Exactness.Composition
public import ReasLib.CategoryTheory.Functor.Exactness.Pointwise
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of formal-coproduct Cech functors

The formal-coproduct Cech construction is factored into its evaluation and
alternating-coface stages.  The one-sided declarations keep the product
exactness hypothesis on the colimit side only.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

namespace CategoryTheory.Limits.FormalCoproduct

variable {C : Type u} [Category.{v} C]
variable {A : Type u'} [Category.{v'} A]

variable (E : SimplicialObject (FormalCoproduct.{w} C))

namespace cosimplicialObjectFunctor

end cosimplicialObjectFunctor

namespace cochainComplexFunctor

end cochainComplexFunctor

end CategoryTheory.Limits.FormalCoproduct
