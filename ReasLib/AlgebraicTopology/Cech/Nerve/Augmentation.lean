/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Nerve.Coskeletal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018J

# Factoring an augmentation through its Cech nerve

The bundled factorization identifies the unit of `cechNerveAdjunction`.  The fixed-augmentation
map needs only one Cech nerve and is assembled from two independent APIs: the augmentation's
compatible identity zero-simplex and reconstruction from compatible Cech zero-simplex data.
Thus the raw source-facing map shares the classifier used by the general coskeletality theorem
instead of repeating its degreewise wide-pullback construction.
-/

@[expose] public section

open CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace Augmented.Cech

section Core

variable (E : SimplicialObject.Augmented C)
variable [(Augmented.toArrow.obj E).HasCechNerve]

end Core

end Augmented.Cech

namespace Augmentation.Cech

variable {X : C} {V : SimplicialObject C}
variable (epsilon : V ⟶ (const C).obj X)

variable [(Arrow.mk (epsilon.app (op ⦋0⦌))).HasCechNerve]

end Augmentation.Cech

namespace Augmented.Cech

section Fixed

variable (E : SimplicialObject.Augmented C)
variable [(Augmented.toArrow.obj E).HasCechNerve]

end Fixed

section Global

variable [∀ f : Arrow C, f.HasCechNerve]

end Global

end Augmented.Cech

end CategoryTheory.SimplicialObject
