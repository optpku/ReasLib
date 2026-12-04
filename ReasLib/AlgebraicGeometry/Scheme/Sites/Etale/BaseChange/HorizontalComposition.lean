/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Map
public import ReasLib.CategoryTheory.Adjunction.BaseChange.HorizontalComposition

/-!
# Horizontal composition for étale base change

This module re-exports the small étale base-change interface and the categorical
constructions for horizontally pasting squares of adjunctions. The latter give the
outer square and the corresponding objectwise composite of base-change morphisms,
using the specified isomorphisms with the composite functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

end AlgebraicGeometry.Scheme.Etale.BaseChange

end
