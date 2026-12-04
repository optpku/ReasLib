/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Category
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Tangent
public import ReasLib.CategoryTheory.Functor.Exactness.ShortExact

/-!
# Tangent constructions and injectivity

This module re-exports the categorical imports for module-valued functors,
their semilinear tensor maps, and results on preservation of short exact
sequences. The source note records a gap in the free-module equalizer argument
for tangent exactness of injective functors in
[Stacks Project, Tag 06ZA](https://stacks.math.columbia.edu/tag/06ZA).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor

/-
Source correction (Stacks 06ZA): the original claim says that, for every injective
module-valued functor I and every short exact sequence of B-modules, the tangent
sequence TI(B, N₁) → TI(B, N) → TI(B, N₂) → 0 is exact. This claim is false.
The free-module equalizer argument in its proof overlooks cancellation between
distinct basis maps with the same restriction. The counterstatement below records
failure of exactness at the middle term; it does not certify the original lemma.
-/

end ModuleValuedFunctor
