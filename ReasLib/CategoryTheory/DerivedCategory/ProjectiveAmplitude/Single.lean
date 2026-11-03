/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import ReasLib.CategoryTheory.DerivedCategory.ProjectiveAmplitude
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective amplitude of single objects

This file connects projective objects and projective-dimension bounds in the heart with the
projective amplitude of their images under the canonical single-object functor.

@stack 0A5N
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

section EnoughProjectives

variable [EnoughProjectives C]

end EnoughProjectives

end CategoryTheory.DerivedCategory
