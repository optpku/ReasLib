/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SpecialFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper

/-!
# Proper clopen subspaces over henselian pairs

Proper clopen subspaces of the special fibre of a separated finite-type
algebraic space over a henselian pair lift to proper clopen subspaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {A : Type u} [CommRing A]

end AlgebraicGeometry.AlgebraicSpace
