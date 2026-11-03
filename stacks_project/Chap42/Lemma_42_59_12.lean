/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Intersection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.BivariantClass AlgebraicGeometry.ChowGroup
open AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
open AlgebraicGeometry.Scheme.VectorBundleK0
open scoped Topology

noncomputable section

universe u

/- Lemma 42.59.12 (1): A locally finite-type morphism of regular schemes is a local complete
intersection morphism. -/

/- Lemma 42.59.12 (2): Gysin pullback preserves the rational intersection product for
quasi-compact regular finite-dimensional schemes with affine diagonal. -/

