/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.FiberPair
import StacksCheckRecall

@[expose] public section

universe u v

namespace CategoryTheory

namespace FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {X Y : Groupoids C} {F : X ⟶ Y}

/- Lemma 4.42.5: fiberwise faithfulness and representability of the fiber-pair presheaves imply
relative representability. The textbook phrases the second hypothesis after choosing pullbacks
in `Y`; the choice-independent predicate `fiberPairClasses.representable` instead
quantifies a slice-Yoneda representative of each fiber object, which is the stable formal
interface. -/

end FiberedCategoryOver.Groupoids

end CategoryTheory
