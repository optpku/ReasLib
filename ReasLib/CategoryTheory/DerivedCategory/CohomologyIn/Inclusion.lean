/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inclusions Between Cohomology-In Subcategories

An inclusion of coefficient object properties induces fully faithful functors between the
corresponding cohomology-in subcategories.  This leaf exposes those functors uniformly for the
unbounded, bounded-below, bounded-above, and bounded derived categories.
-/

@[expose] public section

noncomputable section

universe w u v

open CategoryTheory

namespace CategoryTheory

open ObjectProperty

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace DerivedCategory.CohomologyIn

namespace inclusion

end inclusion

end DerivedCategory.CohomologyIn

namespace DerivedCategory.Plus.CohomologyIn

/-- An inclusion of coefficient properties induces an inclusion of bounded-below
cohomology-in subcategories. -/
@[stacks 06UQ "inclusion of bounded-below cohomology-in subcategories"]
noncomputable def inclusion {P Q : ObjectProperty A} (h : P ≤ Q) :
    DerivedCategory.Plus.CohomologyIn P ⥤ DerivedCategory.Plus.CohomologyIn Q :=
  ObjectProperty.ιOfLE (monotone h)

namespace inclusion

/-- The bounded-below cohomology-in inclusion commutes with the canonical full-subcategory
inclusions. -/
@[stacks 06UQ "bounded-below cohomology-in inclusion comparison"]
noncomputable def compιIso {P Q : ObjectProperty A} (h : P ≤ Q) :
    inclusion h ⋙ (DerivedCategory.Plus.cohomologyIn Q).ι ≅
      (DerivedCategory.Plus.cohomologyIn P).ι :=
  ObjectProperty.ιOfLECompιIso (monotone h)

end inclusion

end DerivedCategory.Plus.CohomologyIn

namespace DerivedCategory.Minus.CohomologyIn

/-- An inclusion of coefficient properties induces an inclusion of bounded-above
cohomology-in subcategories. -/
@[stacks 06UQ "inclusion of bounded-above cohomology-in subcategories"]
noncomputable def inclusion {P Q : ObjectProperty A} (h : P ≤ Q) :
    DerivedCategory.Minus.CohomologyIn P ⥤ DerivedCategory.Minus.CohomologyIn Q :=
  ObjectProperty.ιOfLE (monotone h)

namespace inclusion

/-- The bounded-above cohomology-in inclusion commutes with the canonical full-subcategory
inclusions. -/
@[stacks 06UQ "bounded-above cohomology-in inclusion comparison"]
noncomputable def compιIso {P Q : ObjectProperty A} (h : P ≤ Q) :
    inclusion h ⋙ (DerivedCategory.Minus.cohomologyIn Q).ι ≅
      (DerivedCategory.Minus.cohomologyIn P).ι :=
  ObjectProperty.ιOfLECompιIso (monotone h)

end inclusion

end DerivedCategory.Minus.CohomologyIn

namespace DerivedCategory.Bounded.CohomologyIn

/-- An inclusion of coefficient properties induces an inclusion of bounded cohomology-in
subcategories. -/
@[stacks 06UQ "inclusion of bounded cohomology-in subcategories"]
noncomputable def inclusion {P Q : ObjectProperty A} (h : P ≤ Q) :
    DerivedCategory.Bounded.CohomologyIn P ⥤ DerivedCategory.Bounded.CohomologyIn Q :=
  ObjectProperty.ιOfLE (monotone h)

namespace inclusion

/-- The bounded cohomology-in inclusion commutes with the canonical full-subcategory
inclusions. -/
@[stacks 06UQ "bounded cohomology-in inclusion comparison"]
noncomputable def compιIso {P Q : ObjectProperty A} (h : P ≤ Q) :
    inclusion h ⋙ (DerivedCategory.Bounded.cohomologyIn Q).ι ≅
      (DerivedCategory.Bounded.cohomologyIn P).ι :=
  ObjectProperty.ιOfLECompιIso (monotone h)

end inclusion

end DerivedCategory.Bounded.CohomologyIn

end CategoryTheory
