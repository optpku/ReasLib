/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Koszul.Family
public import ReasLib.RingTheory.Sequence.Regularity.ClosedFiber
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension

/-!
# Koszul complexes and closed fibers

This module re-exports Koszul complexes for families in the derived category and derived
extension of scalars. It also brings together quotient presentations of residue-field
fibers and results on lifting regular sequences from the closed fiber of a flat local map.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open IsLocalRing
open scoped TensorProduct Algebra.TensorProduct.Right

universe u v

namespace CategoryTheory.DerivedCategory

end CategoryTheory.DerivedCategory
