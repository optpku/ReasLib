/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# The chaotic Grothendieck topology

The bottom Grothendieck topology is the chaotic topology: every presheaf is a sheaf.  This file
records the resulting canonical instances so that constructions on presheaves can be reused on
chaotic sites without rebuilding local topology data at each call site.

@stack 08PF
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uC vC uA vA uB vB w

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]

namespace Functor

end Functor

namespace GrothendieckTopology

end GrothendieckTopology

/-- On the bottom topology, every sheaf is already its underlying presheaf. -/
@[stacks 08PF "chaotic sheaf-to-presheaf equivalence"]
instance sheafToPresheaf_bot_isEquivalence {A : Type uA} [Category.{vA} A] :
    (sheafToPresheaf (⊥ : GrothendieckTopology C) A).IsEquivalence :=
  (sheafBotEquivalence A).isEquivalence_functor

end CategoryTheory
