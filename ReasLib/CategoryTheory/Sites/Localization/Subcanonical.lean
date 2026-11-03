/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements
public import ReasLib.CategoryTheory.RepresentablePresheaf.Elements.OverEquivalence

/-! # Representable slice comparison with small coefficients

The category-of-elements equivalence works at the hom universe, so no resizing
axiom is needed for small étale sheaves of `Type u`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.SubcanonicalSlice

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]

end CategoryTheory.GrothendieckTopology.SubcanonicalSlice

