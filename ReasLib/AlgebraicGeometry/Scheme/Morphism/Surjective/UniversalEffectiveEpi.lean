/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.CategoryTheory.Sites.Family.UniversalEffectiveEpi

/-!
# Surjectivity of coproducts of universally effective epimorphic families

This file records surjectivity of the coproduct morphism associated to a universally
effective epimorphic family of schemes or affine schemes.
-/

@[expose] public section

open CategoryTheory

universe u

