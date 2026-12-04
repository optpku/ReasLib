/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing.NoetherPairing
public import ReasLib.Algebra.Module.RelativeDualizing.Product
public import ReasLib.RingTheory.Kaehler.NoetherDifferent.BaseChange
public import ReasLib.RingTheory.Kaehler.NoetherDifferent.Prod

/-!
# Base-change and product imports for the Noether pairing

This module collects the relative dualizing and Noether different imports
for scalar extension and finite products. The exports include the canonical
algebra map from a base-changed finite model, componentwise algebra structures
on products, and tensor-product constructions for both operations.
-/

@[expose] public section

open AlgebraicGeometry
open Algebra.FiniteType
open Algebra.FiniteType.QuasiFinite
open scoped Algebra.Product TensorProduct

universe u v

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule
