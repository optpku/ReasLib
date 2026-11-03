/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupScheme.FixedPoints
public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.Powers
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exercise 111.65.6 (Fixed points)

Over an algebraically closed field, actions of multiplicative tori on projective
varieties have rational fixed points, while a connected group scheme may act on
a smooth projective variety with none.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.MultiplicativeGroup
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry CategoryTheory MonObj

noncomputable section

/- Exercise 111.65.6 (Fixed points) (1): every action of `𝔾ₘ` over an algebraically
closed field on a projective variety has a rational fixed point. -/

/- Exercise 111.65.6 (Fixed points) (2): every action of a finite product of
𝔾ₘ on a projective variety over an algebraically closed field has a rational fixed point. -/

/- Exercise 111.65.6 (Fixed points) (3): a connected group scheme can act on a
smooth projective variety without a rational fixed point. -/

