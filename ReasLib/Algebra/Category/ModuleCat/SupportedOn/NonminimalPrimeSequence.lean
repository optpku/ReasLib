/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.NonminimalPrimes
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.PointTerms

/-!
# Nonminimal primes and pointwise support data

This module re-exports the nonminimal points of a subset of the prime spectrum
and the support pairs that control intersections with principal closed sets.
It also brings together the complementary minimal-point subcategory, the
extension of a prime ideal to its local ring, and the language of exact sequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open scoped ZeroObject

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

end CategoryTheory.ModuleCat.SupportedOn
