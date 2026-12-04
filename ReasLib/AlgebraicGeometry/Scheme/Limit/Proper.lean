/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Proper morphisms and base change along inverse systems

This module re-exports the theory of proper morphisms of schemes, which are
separated, of finite type, and universally closed. It also exports the
construction of base changes of a morphism between quasi-compact,
quasi-separated schemes to later stages of an inverse system with affine
transition maps and to its limit.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange

end AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange
