/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pushforward.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Stalks of finite morphisms

This file records finiteness properties of stalk maps at singleton fibers and the corresponding
isomorphism between the stalk of a pushforward module and the original stalk.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsFinite

end AlgebraicGeometry.IsFinite
