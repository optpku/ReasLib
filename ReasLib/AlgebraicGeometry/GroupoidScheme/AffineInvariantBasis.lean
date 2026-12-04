/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Pullback
public import ReasLib.RingTheory.Algebra.TensorProduct.EqLocus
import ReasLib.Algebra.Amitsur.Acyclic

/-!
# Affine invariant basis imports for groupoid schemes

This module re-exports the linear algebra of bases, the pullback API for
groupoid schemes, and equality loci for tensor products of algebras.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
