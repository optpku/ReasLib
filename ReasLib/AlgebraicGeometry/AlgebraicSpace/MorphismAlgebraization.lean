/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AdicThickening.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Algebraization of a compatible system of morphisms of algebraic spaces

A compatible system of morphisms between the adic stages of algebraic spaces over a
complete Noetherian affine base algebraizes when the source is proper and the
target is quasi-separated and locally of finite type. When the target is
separated of finite type, the algebraizing morphism is unique.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
