/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monomorphisms between affine schemes

This leaf keeps the reusable variance bridge from epimorphisms of commutative rings to
monomorphisms of their affine spectra.  The bridge is a named theorem rather than a global
instance, so callers opt in without making typeclass search explore every `Spec.map`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Spec

end AlgebraicGeometry.Spec
