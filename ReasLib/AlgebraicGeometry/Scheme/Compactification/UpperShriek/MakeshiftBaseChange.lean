/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.LocalDescription
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.BaseChange.Perfect

/-!
# Affine inputs for upper-shriek base change

This module re-exports the local description interface for upper shriek and the
module-category base-change interface for perfect ring maps. These imports bring
together bounded-below affine models for quasicoherent cohomology and the
Tor-independence framework used in base change.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.Plus.CohomologyIn
open RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of

end AlgebraicGeometry.Scheme.Compactification.Of
