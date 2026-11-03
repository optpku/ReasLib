/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Preadditive
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left.Map.Zero

/-!
# Zero Maps of Variable-Upper-Bound Resolutions

This file specializes the neutral zero-map calculus to variable-upper-bound termwise left
resolutions. The underlying data remain owned by the neutral resolution-map API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.Minus.TermsIn.QuasiIsoFrom.Map

variable {A : Type u} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]
  {P : ObjectProperty A}
  {K L M : CochainComplex A ℤ} {f : K ⟶ L} {g : L ⟶ M}
  {R : QuasiIsoFrom P K} {S : QuasiIsoFrom P L} {T : QuasiIsoFrom P M}

end CochainComplex.Minus.TermsIn.QuasiIsoFrom.Map

