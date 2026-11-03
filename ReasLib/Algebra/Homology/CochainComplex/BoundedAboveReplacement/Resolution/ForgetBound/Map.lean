/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting the Cutoff of Maps of Bounded-Above Resolutions

Cutoff-forgetting acts on maps over arbitrary cochain maps, not only on morphisms inside one
resolution fiber. This file records that operation and its computation and transport API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.Map

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
  {P : ObjectProperty A} {a : ℤ}
  {K L M : CochainComplex A ℤ} {f : K ⟶ L} {g : L ⟶ M}
  {R : QuasiIsoFrom P a K} {S : QuasiIsoFrom P a L} {T : QuasiIsoFrom P a M}

end CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.Map

