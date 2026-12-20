/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive Maps of Variable-Lower-Bound Resolutions

This file specializes the dependent preadditive calculus for maps of right resolutions to
variable-lower-bound termwise resolutions of cochain complexes.  The base cochain map changes
under addition, negation, and subtraction, so all compatibility laws retain their explicit
reindexing.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.Plus.TermsIn.QuasiIsoTo.Map

variable {A : Type u} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]
  {P : ObjectProperty A}

variable {K L M : CochainComplex A ℤ} {f g : K ⟶ L} {h k : L ⟶ M}
  {R : QuasiIsoTo P K} {S : QuasiIsoTo P L} {T : QuasiIsoTo P M}

private theorem eq_of_modelHom_eq {m n : Map f R S} (hmn : m.modelHom = n.modelHom) :
    m = n := by
  cases m
  cases n
  cases hmn
  rfl

end CochainComplex.Plus.TermsIn.QuasiIsoTo.Map

