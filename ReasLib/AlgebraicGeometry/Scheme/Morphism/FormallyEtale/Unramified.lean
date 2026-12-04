/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

/-!
# Formal étaleness, flatness, and unramified morphisms

This module re-exports formal étaleness, flatness, and the two unramifiedness
classes for scheme morphisms. Unramified morphisms are formally unramified and
locally of finite type. The G-unramified class requires formal unramifiedness
and local finite presentation.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Unramified

end AlgebraicGeometry.Unramified
