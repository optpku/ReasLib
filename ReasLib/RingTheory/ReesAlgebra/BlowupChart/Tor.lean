/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart

/-!
# Affine blowup charts and module Tor

This module re-exports affine blowup charts of Rees algebras, constructed by
degree-zero homogeneous localization at a degree-one element. It also
re-exports module Tor notation and the abelian and projective module category
infrastructure.
-/

@[expose] public section

open CategoryTheory
open scoped AffineBlowupChart ModuleTor

universe u

