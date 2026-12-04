/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective space and finiteness

This module re-exports standard projective space over an affine base, constructed
as the projective spectrum of a graded polynomial ring, and its structure
morphism. It also exposes closed immersions of schemes, finite modules, and
algebras of finite type.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace ProjectiveSpace

end ProjectiveSpace
end AlgebraicGeometry
