/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Horseshoe
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map.Zero
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps in Property-Indexed Bounded-Above Horseshoes

This file exposes the two arrows of a property-indexed bounded-above horseshoe as maps of left
resolutions.  It also records their model and cochain computations and their zero composite.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.Minus.TermsIn.QuasiIsoFrom.Horseshoe

variable {A : Type u} [Category.{v} A] [Abelian A]
  {P : ObjectProperty A}
  {S : ShortComplex (CochainComplex A ℤ)}
  {R : QuasiIsoFrom P S.X₃}

end CochainComplex.Minus.TermsIn.QuasiIsoFrom.Horseshoe
