/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalPolynomialSystem

/-!
# Scheme-theoretic properties for the universal polynomial family

This module re-exports the universal polynomial family and its projection to
the coefficient scheme, together with étale and syntomic morphisms and regular
schemes. Regularity describes the local rings of schemes, while the étale and
syntomic conditions concern morphisms.
-/


@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace UniversalPolynomialSystem

end UniversalPolynomialSystem
