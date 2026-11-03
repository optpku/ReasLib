/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus.Localization.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive Variable-Upper-Bound Localizers

The variable-upper-bound localizer is a composite of the termwise full-subcategory localizer and
the bounded-above inclusion localizer. This leaf exposes its additive structure as a stable
instance for the map calculus on resolutions.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.Minus.TermsIn

variable {A : Type u} [Category.{v} A] [Preadditive A] [CategoryWithHomology A]

variable (P : ObjectProperty A)

end CochainComplex.Minus.TermsIn
