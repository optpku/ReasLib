/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.Cech.Nerve.SplitEpi.Section
public import ReasLib.AlgebraicTopology.Cech.Existence
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv

@[expose] public section

/-!
@stack 019P

# Homotopy contraction of a split Čech nerve

The extra degeneracy on the augmented Čech nerve of a split epimorphism contracts the
section-induced endomorphism to the identity.  The API is attached to the bundled
`CategoryTheory.SplitEpi`; explicit section data enters through `SplitEpi.mk`.
-/

open CategoryTheory
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : C} {f : X ⟶ Y}
variable [(Arrow.mk f).HasCechNerve]

namespace SplitEpi

namespace cechNerve

namespace sectionEndomorphism

namespace homotopy

/-- The component family of the split Čech-nerve contraction, inherited from the canonical
extra degeneracy. -/
@[stacks 019P "split Čech-nerve contraction components"]
def component (S : SplitEpi f) {n : ℕ} (i : Fin (n + 1)) :
    (Arrow.mk f).cechNerve _⦋n⦌ ⟶ (Arrow.mk f).cechNerve _⦋n + 1⦌ :=
  (Arrow.AugmentedCechNerve.extraDegeneracy (Arrow.mk f) S).homotopy.h i

namespace component

namespace face

end face

namespace degeneracy

end degeneracy

end component

end homotopy

end sectionEndomorphism

namespace sectionMap.comp_augmentation

end sectionMap.comp_augmentation

namespace augmentation

end augmentation

end cechNerve

end SplitEpi

end CategoryTheory
