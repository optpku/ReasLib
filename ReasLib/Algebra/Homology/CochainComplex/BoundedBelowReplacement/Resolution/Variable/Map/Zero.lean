/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Preadditive
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map.Zero

/-!
# Zero Maps of Variable-Lower-Bound Resolutions

This file specializes the neutral zero-map calculus to variable-lower-bound termwise right
resolutions. The underlying data remain owned by the neutral resolution-map API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.Plus.TermsIn.QuasiIsoTo.Map

variable {A : Type u} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]
  {P : ObjectProperty A}
  {K L M : CochainComplex A ℤ} {f : K ⟶ L} {g : L ⟶ M}
  {R : QuasiIsoTo P K} {S : QuasiIsoTo P L} {T : QuasiIsoTo P M}

end CochainComplex.Plus.TermsIn.QuasiIsoTo.Map

