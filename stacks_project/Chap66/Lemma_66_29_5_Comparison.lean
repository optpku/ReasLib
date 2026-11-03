/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PullbackStalk
public import stacks_project.Chap66.Definition_66_22_2_EtaleLocalRing

/-!
# Compatibility view of the pullback-stalk comparison

A morphism of algebraic spaces induces functorial maps of étale local rings and a canonical
comparison from scalar extension of a module stalk to the stalk of its pullback.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint
open AlgebraicGeometry.AlgebraicSpace.Modules ModuleCat

universe u

