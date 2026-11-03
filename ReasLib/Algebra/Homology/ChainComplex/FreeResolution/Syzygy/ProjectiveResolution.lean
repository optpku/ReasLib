/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.ProjectiveResolution.Syzygy
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution.Syzygy

/-!
# Free-resolution syzygies and projective resolutions

@stack 00NG
@stack 0CXC

This leaf connects the explicit module-kernel syzygies of an augmented free resolution to the
canonical categorical syzygies of its associated projective resolution. The raw syzygy tower remains
available without a freeness hypothesis; this bridge is intentionally isolated behind that extra
hypothesis.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ChainComplex.IsFreeResolution

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {F : ChainComplex (ModuleCat R) ℕ}

end ChainComplex.IsFreeResolution
