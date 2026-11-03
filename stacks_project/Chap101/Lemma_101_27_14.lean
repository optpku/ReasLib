/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.CoveringFamilyLift
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u v

/- Lemma 101.27.14: A jointly surjective family of flat, locally finitely
presented morphisms of algebraic stacks admits fppf-local lifts of every
target object, with each covering member assigned to a source in the family
and its lifted image isomorphic to the canonical restriction. -/

