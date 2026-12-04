/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Ring
public import ReasLib.AlgebraicGeometry.Scheme.K0.Support

/-!
# Imports for products in Grothendieck groups with support

This module re-exports the ring interface for the Grothendieck group of perfect
complexes and the framework for perfect complexes with prescribed support.
The multiplication comes from derived tensor product, which confines the
support of a product to the intersection of the supports of its factors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0WithSupport

end AlgebraicGeometry.Scheme.K0WithSupport
