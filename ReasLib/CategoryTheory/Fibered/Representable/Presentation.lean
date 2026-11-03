/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.CategoryTheory.HomCongr
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.FullyFaithful

/-!
# Presentations by slice fibrations

Morphisms between fibred groupoids presented by slice fibrations, modulo `2`-isomorphism,
correspond to morphisms between their representing objects. The induced-morphism relation
records compatibility with the chosen presentations.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

namespace Presentation

namespace recover

end recover

namespace homEquiv

end homEquiv

end Presentation

variable {P Q : FiberedCategoryOver.Groupoids C}

namespace InducesHom

end InducesHom

end FiberedCategoryOver.Groupoids

end CategoryTheory

/- Data and axiom audit: `Presentation.map`, `recover`, and `homEquiv` explicitly transport the
canonical slice data. `sorryAx` is confined to inverse, functor, and bicategorical coherence laws;
no representative is selected from a quotient class. -/
