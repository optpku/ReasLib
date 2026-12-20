/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Isomorphisms, Zero Objects, and Shifts for Cohomology-In Properties

The degreewise cohomology condition is invariant under derived isomorphisms and shifts, and it
contains zero as soon as the coefficient property does.  These facts require only the matching
structural assumptions on the coefficient property, not a weak Serre hypothesis.
-/

noncomputable section

open scoped CategoryTheory ZeroObject

universe w u v

open CategoryTheory

namespace CategoryTheory

open Limits ObjectProperty

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace DerivedCategory.CohomologyIn

/-- Degreewise cohomology membership is invariant under isomorphisms when the coefficient
property is. -/
@[stacks 06UQ "isomorphism invariance of cohomology-in objects"]
instance closedUnderIso (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] :
    (DerivedCategory.cohomologyIn P).IsClosedUnderIsomorphisms where
  of_iso e hK n := P.prop_of_iso ((DerivedCategory.homologyFunctor A n).mapIso e) (hK n)

/-- The cohomology-in property contains a zero object whenever the coefficient property does. -/
@[stacks 06UQ "zero object in a cohomology-in subcategory"]
instance containsZero (P : ObjectProperty A) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] :
    (DerivedCategory.cohomologyIn P).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun n ↦
    P.prop_of_isZero ((DerivedCategory.homologyFunctor A n).map_isZero (isZero_zero _))⟩

/-- The cohomology-in property is stable under every integral shift. -/
@[stacks 06UQ "shift stability of cohomology-in objects"]
instance stableUnderShift (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] :
    (DerivedCategory.cohomologyIn P).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift K hK i := P.prop_of_iso
        (((DerivedCategory.homologyFunctor A 0).shiftIso n i (n + i) rfl).symm.app K)
        (hK (n + i)) }

end DerivedCategory.CohomologyIn

namespace DerivedCategory.Plus.CohomologyIn

end DerivedCategory.Plus.CohomologyIn

namespace DerivedCategory.Minus.CohomologyIn

end DerivedCategory.Minus.CohomologyIn

namespace DerivedCategory.Bounded.CohomologyIn

end DerivedCategory.Bounded.CohomologyIn

section

variable (P : ObjectProperty A) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]

#guard_msgs(drop info) in
#synth (DerivedCategory.Plus.cohomologyIn P).IsClosedUnderIsomorphisms
#guard_msgs(drop info) in
#synth (DerivedCategory.Plus.cohomologyIn P).ContainsZero
#guard_msgs(drop info) in
#synth (DerivedCategory.Plus.cohomologyIn P).IsStableUnderShift ℤ
#guard_msgs(drop info) in
#synth (DerivedCategory.Minus.cohomologyIn P).IsClosedUnderIsomorphisms
#guard_msgs(drop info) in
#synth (DerivedCategory.Minus.cohomologyIn P).ContainsZero
#guard_msgs(drop info) in
#synth (DerivedCategory.Minus.cohomologyIn P).IsStableUnderShift ℤ
#guard_msgs(drop info) in
#synth (DerivedCategory.Bounded.cohomologyIn P).IsClosedUnderIsomorphisms
#guard_msgs(drop info) in
#synth (DerivedCategory.Bounded.cohomologyIn P).ContainsZero
#guard_msgs(drop info) in
#synth (DerivedCategory.Bounded.cohomologyIn P).IsStableUnderShift ℤ

end

end CategoryTheory
