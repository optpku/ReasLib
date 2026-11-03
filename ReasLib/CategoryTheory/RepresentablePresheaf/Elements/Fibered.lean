/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.RepresentablePresheaf.Elements.OverEquivalence
public import ReasLib.CategoryTheory.Fibered.InSets.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Elements
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0178

# Representable elements as a fibred slice category

The representable-elements equivalence is bundled over the base as an equivalence of categories
fibred in sets. The underlying ordinary equivalence and its computations live in the lighter
`RepresentablePresheaf.Elements.OverEquivalence` leaf.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Opposite CategoryOfElements
open scoped Bicategory RepresentablePresheaf

variable {C : Type u} [Category.{v} C]

namespace RepresentablePresheaf.Elements

namespace comparison

namespace inverse

end inverse

namespace quasiInverse

end quasiInverse

namespace quasiInverse

end quasiInverse

end comparison

namespace fiberedEquivalence

/-! The unit computations of the representable-elements equivalence. -/
namespace unit

end unit

/-! The counit computations of the representable-elements equivalence. -/
namespace counit

end counit
end fiberedEquivalence
end RepresentablePresheaf.Elements
end CategoryTheory
