/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Zero
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Adjunction
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck

/-!
# Restriction to objects for abelian presheaves

Restricting an abelian presheaf to the discrete category of objects gives its
family of values. Right Kan extension along the inclusion sends a family of
abelian groups back to a presheaf. These are the functors used in the Stacks
Project's construction of functorial injective embeddings for abelian presheaves.

## References

* The Stacks Project, [Abelian presheaves on a category](https://stacks.math.columbia.edu/tag/01DJ).
-/

@[expose] public section

open CategoryTheory.Limits
open scoped CategoryTheory

universe v u

namespace CategoryTheory

noncomputable section

namespace AbelianPresheaf

variable (C : Type u) [Category.{v} C]

/-- The inclusion of the discrete category of objects of `Cᵒᵖ` into `Cᵒᵖ`. -/
abbrev objectInclusion : Discrete Cᵒᵖ ⥤ Cᵒᵖ :=
  Discrete.functor (fun X : Cᵒᵖ ↦ X)

/-- Restriction of an abelian presheaf to the discrete category of objects of `Cᵒᵖ`. -/
@[stacks 01DK "restriction to objects"]
abbrev objectRestriction :
    (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⥤
      (Discrete Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :=
  (Functor.whiskeringLeft (Discrete Cᵒᵖ) Cᵒᵖ AddCommGrpCat.{max u v}).obj
    (objectInclusion C)

/-- Right Kan extension along the inclusion of the discrete category of objects. -/
@[stacks 01DK "right Kan extension from objects"]
abbrev objectCorestriction :
    (Discrete Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⥤
      (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :=
  (objectInclusion C).ran

namespace Discrete

section

variable [HasFunctorialInjectives AddCommGrpCat.{max u v}]

end

end Discrete

variable [HasFunctorialInjectives AddCommGrpCat.{max u v}]

end AbelianPresheaf

end

end CategoryTheory
