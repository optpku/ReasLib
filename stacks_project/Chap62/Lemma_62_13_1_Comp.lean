/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Composition

/-!
# Composition of families of cycles on fibres

The composition operation takes a family on fibres of `X / Y` and a family
on fibres of `Y / S` to a family on fibres of `X / S`.
-/

open AlgebraicGeometry CategoryTheory

universe u

