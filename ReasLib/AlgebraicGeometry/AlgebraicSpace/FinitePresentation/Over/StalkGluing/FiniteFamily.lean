/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Pi.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePresentation.Over.StalkGluing
public import ReasLib.AlgebraicGeometry.Scheme.Topology.Stalk

/-!
# Finite-presentation glueing near a family of closed points

The Pi-assembled cospan of finite-presentation base-change functors associated
to an open `U ⊆ S` and a family of stalk maps `S.fromSpecStalk (s i)`, together
with the comparison functor into the corresponding 2-fibre product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoricalPullback
open scoped CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePresentationOver

variable {ι : Type} {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.FinitePresentationOver
