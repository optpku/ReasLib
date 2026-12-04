/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Finite morphisms and invertible scheme modules

This module re-exports the theory of finite morphisms of schemes and the basic
theory of tensor-invertible modules on a scheme. Finite morphisms are affine
locally induced by ring maps for which the target ring is a finite module over
the source ring.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
