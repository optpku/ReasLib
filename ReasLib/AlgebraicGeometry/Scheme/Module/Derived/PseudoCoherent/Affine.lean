/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent

/-!
# Pseudo-coherence and the affine tilde construction

This module re-exports the tilde construction taking a module over a
commutative ring to its associated sheaf on the spectrum. It also re-exports
pseudo-coherence for complexes and derived objects over rings and the
corresponding framework for sheaves of modules on ringed spaces.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.tilde

end AlgebraicGeometry.tilde
