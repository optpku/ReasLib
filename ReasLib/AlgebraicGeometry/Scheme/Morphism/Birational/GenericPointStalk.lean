/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.Objects
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.OpenSubschemes

/-!
# Birationality via Generic-Point Stalks

This file characterizes birationality of irreducible schemes locally of finite
presentation over a base by compatible isomorphisms of their generic-point stalks.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace Scheme

end Scheme

end AlgebraicGeometry
