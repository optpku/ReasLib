/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.AffineDescent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.ClosedImmersion

/-!
# Immersions and locality on the target

This module re-exports the theory of scheme immersions, including their
factorization as a closed immersion followed by an open immersion. It also
brings in the target-local imports for closed immersions and affine descent.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsImmersion

end AlgebraicGeometry.IsImmersion
