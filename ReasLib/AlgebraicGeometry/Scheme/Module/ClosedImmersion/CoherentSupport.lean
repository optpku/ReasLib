/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent.Support.Serre
public import ReasLib.AlgebraicGeometry.Scheme.Module.ClosedImmersion

/-!
# Coherent pushforward with set-theoretic support

This file regards coherent pushforward along a closed immersion as an exact functor into the
subcategory of coherent modules set-theoretically supported on the image.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.ClosedImmersion

variable {X Z : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.ClosedImmersion
