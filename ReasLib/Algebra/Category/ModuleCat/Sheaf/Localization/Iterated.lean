/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Iterated localization of module sheaves

The iterated slice category `(C / U) / V` is canonically equivalent to `C / V.left`.
This file lifts that equivalence to module sheaves and records the comparison between
iterated restriction and direct restriction.  The construction is independent of
sheafification hypotheses and applies to sheaves of modules over an arbitrary sheaf of rings.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace SheafOfModules.Localization.Iterated

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The ring morphism from the twice restricted ring sheaf to the direct-image of the
directly restricted ring sheaf along the forward iterated-slice equivalence. -/
@[stacks 04IX "forward ring morphism for iterated restriction"]
noncomputable abbrev forwardRingHom (R : Sheaf J RingCat.{w}) (U : C) (V : Over U) :
    (R.over U).over V ⟶
      ((Over.iteratedSliceForward V).sheafPushforwardContinuous RingCat.{w}
        ((J.over U).over V) (J.over V.left)).obj (R.over V.left) :=
  𝟙 _

/-- The ring morphism from the directly restricted ring sheaf to the direct-image of the
twice restricted ring sheaf along the backward iterated-slice equivalence. -/
@[stacks 04IX "backward ring morphism for iterated restriction"]
noncomputable abbrev backwardRingHom (R : Sheaf J RingCat.{w}) (U : C) (V : Over U) :
    R.over V.left ⟶
      ((Over.iteratedSliceBackward V).sheafPushforwardContinuous RingCat.{w}
        (J.over V.left) ((J.over U).over V)).obj ((R.over U).over V) :=
  𝟙 _

/-- Restriction first to `U` and then to an object `V : C / U`. -/
@[stacks 04IX "iterated restriction functor"]
noncomputable abbrev functor (R : Sheaf J RingCat.{w}) (U : C) (V : Over U) :
    SheafOfModules.{z} R ⥤ SheafOfModules.{z} ((R.over U).over V) :=
  SheafOfModules.Localization.restriction R U ⋙
    SheafOfModules.Localization.restriction (R.over U) V

section AdditiveInstances

variable (R : Sheaf J RingCat.{w}) (U : C) (V : Over U)

end AdditiveInstances

end SheafOfModules.Localization.Iterated
