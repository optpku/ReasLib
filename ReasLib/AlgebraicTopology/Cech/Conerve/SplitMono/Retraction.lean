/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.Cech.Conerve.Coprojection
public import Mathlib.AlgebraicTopology.CechNerve
public import ReasLib.AlgebraicTopology.Cech.Nerve.SplitEpi.Section
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Retractions of split Čech conerves

This module owns the functorial Čech-conerve retract associated to a bundled split
monomorphism.  An explicit retraction and its identity enter this API through `SplitMono.mk`.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : C} {f : X ⟶ Y}
variable [(Arrow.mk f).HasCechConerve]

namespace SplitMono

namespace cechConerve

namespace retractionEndomorphism

namespace map

end map

end retractionEndomorphism

namespace retraction

/-- The degreewise retraction from the Čech conerve to the source of a split monomorphism. -/
@[stacks 019Z "degreewise split Čech-conerve retraction"]
def app (r : SplitMono f) (n : SimplexCategory) :
    ((Arrow.mk f).cechConerve.obj n) ⟶ X :=
  Arrow.cechConerve.desc (Arrow.mk f) n (𝟙 X)
    (fun _ : Fin (n.len + 1) ↦ r.retraction) (fun _ ↦ r.id)

namespace hom

end hom

end retraction

namespace coaugmentation

end coaugmentation

namespace retraction

end retraction

end cechConerve

end SplitMono

end CategoryTheory
