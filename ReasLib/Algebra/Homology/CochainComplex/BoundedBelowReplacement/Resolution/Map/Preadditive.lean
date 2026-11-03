/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Map.Zero
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive Maps of Fixed-Lower-Bound Resolutions

This file specializes the dependent additive operations on neutral right-resolution maps. The
base cochain map changes with the operation, so the resulting family remains dependently typed.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo.Map

variable {A : Type u} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]
  {P : ObjectProperty A} {a : ℤ}
  {K L : CochainComplex A ℤ} {f g : K ⟶ L}
  {R : QuasiIsoTo P a K} {S : QuasiIsoTo P a L}

end CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo.Map

