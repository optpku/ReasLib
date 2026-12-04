/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalAcyclicity
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Étale local acyclicity and base-change hypotheses

This module reexports the local acyclicity setup, including constant
`ℤ/nℤ` étale sheaves and the embedding of abelian étale sheaves into the
derived category in degree zero. It also exports the affine, finite-type,
integral, and quasi-finite morphism APIs used to formulate base-change
hypotheses.
-/

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

@[expose] public section

universe u v

namespace AlgebraicGeometry.Scheme

open EtaleVanishingCycles

end AlgebraicGeometry.Scheme
