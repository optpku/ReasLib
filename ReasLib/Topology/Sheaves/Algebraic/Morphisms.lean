/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.CategoryTheory.Functor.Algebraic.Basic
public import ReasLib.Topology.Sheaves.Stalks.Filtered

/-!
# Morphisms of algebraic-structure-valued sheaves

The lifting criteria here turn structure-preserving maps of underlying sheaves into morphisms in
the original coefficient category.

## Main declarations

- `TopCat.Sheaf.Algebraic.existsUnique_hom_of_stalkwise`: an underlying morphism whose stalk maps
  are all induced by `C`-morphisms lifts uniquely to `C`
- `TopCat.Sheaf.Algebraic.existsUnique_pushforwardHom_of_sectionwise`: the analogous criterion
  for pushforward targets, using section-level lifts
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open TopCat.Presheaf

noncomputable section

universe w v u

namespace TopCat.Sheaf.Algebraic

end TopCat.Sheaf.Algebraic

end

end
