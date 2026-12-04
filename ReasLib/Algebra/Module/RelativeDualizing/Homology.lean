/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.Finite
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.OpenImmersion

/-!
# Homological prerequisites for relative duality

This module collects the relative-duality imports and the upper-shriek
interfaces for finite ring maps and open immersions. Through these interfaces
it exposes derived coextension for maps with invertible kernel, polynomial
presentations for composition, and the perfect base-change interface.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.ModuleCat.UpperShriek

noncomputable section

universe u

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule
