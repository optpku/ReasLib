/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map.Zero
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left.Map.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive Maps of Variable-Upper-Bound Resolutions

This file specializes the dependent preadditive calculus for maps of left resolutions to
variable-upper-bound termwise resolutions of cochain complexes.  The base cochain map changes
under addition, negation, and subtraction, so all compatibility laws retain their explicit
reindexing.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.Minus.TermsIn.QuasiIsoFrom.Map

variable {A : Type u} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]
  {P : ObjectProperty A}

variable {K L M : CochainComplex A ℤ} {f g : K ⟶ L} {h k : L ⟶ M}
  {R : QuasiIsoFrom P K} {S : QuasiIsoFrom P L} {T : QuasiIsoFrom P M}

end CochainComplex.Minus.TermsIn.QuasiIsoFrom.Map

