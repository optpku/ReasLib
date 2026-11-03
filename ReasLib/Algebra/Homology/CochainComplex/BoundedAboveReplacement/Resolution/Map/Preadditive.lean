/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Map.Zero
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left.Map.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive Maps of Fixed-Upper-Bound Resolutions

This file specializes the dependent additive operations on neutral left-resolution maps. The
base cochain map changes with the operation, so the resulting family remains dependently typed.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.Map

variable {A : Type u} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]
  {P : ObjectProperty A} {a : ℤ}
  {K L : CochainComplex A ℤ} {f g : K ⟶ L}
  {R : QuasiIsoFrom P a K} {S : QuasiIsoFrom P a L}

end CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.Map

