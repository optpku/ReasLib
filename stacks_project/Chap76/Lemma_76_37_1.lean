/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FinitePresentation.DenseOpen
import StacksCheckRecall

/-!
# Extending finite presentation from a dense open of algebraic spaces

A finite-type quasicoherent module on an algebraic space, flat over a locally
finitely presented morphism, is finitely presented if its restriction above a
quasi-compact scheme-theoretically dense open of the base is finitely presented.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 76.37.1: A finite-type quasicoherent module flat over a locally finitely
presented morphism of algebraic spaces is finitely presented if its restriction above a
quasi-compact scheme-theoretically dense open subspace is finitely presented. -/

