/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Descent
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Codimension grading for bivariant Gysin theory

This module re-exports the Gysin descent interface, which brings codimension-
graded Chow groups and relative cycles together with Gysin factorizations and
flat pullback. It also imports tensor products and lemmas for indexed families.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Gysin

open Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.BivariantClass.Gysin
