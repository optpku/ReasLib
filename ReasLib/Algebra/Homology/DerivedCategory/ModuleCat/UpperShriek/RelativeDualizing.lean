/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.Preservation
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.BaseChange.RelativeDualizing
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Gorenstein
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative
public import ReasLib.RingTheory.RingHom.Perfect.Flat
public import ReasLib.RingTheory.RingHom.Fiber.FiniteType
public import ReasLib.RingTheory.Algebra.TensorProduct.Noetherian

/-!
# Upper shriek and relative dualizing complexes

This module gathers the upper shriek imports for base change and finite
cohomology, together with relative perfect complexes and the ingredients for
relative dualizing complexes, including derived internal Hom and the
multiplication map from an algebra's tensor square. It also re-exports the
Gorenstein condition, finite type fibers, and Noetherianity of tensor products
in the finitely generated setting.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open CategoryTheory.ModuleCat
open CategoryTheory.ModuleCat.UpperShriek
open DerivedCategory.TStructure
open scoped TensorProduct

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

end CategoryTheory.ModuleCat.UpperShriek.Presentation
