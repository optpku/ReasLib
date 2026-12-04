/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

/-!
# Finite and unramified morphisms

This module re-exports the theories of finite and unramified scheme morphisms
alongside purely inseparable ring homomorphisms. The latter import expresses
pure inseparability in terms of the induced algebra structure and includes
closure under composition for maps between fields.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Unramified

end AlgebraicGeometry.Unramified
