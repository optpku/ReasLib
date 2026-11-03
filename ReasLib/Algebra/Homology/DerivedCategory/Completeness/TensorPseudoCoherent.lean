/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completion and pseudo-coherent tensor factors

Over a Noetherian ring, derived completion of a bounded-above complex commutes with derived
tensoring by a pseudo-coherent complex.  The finite-module case is exposed through the canonical
degree-zero embedding.

@stack 0EEV
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DerivedTensorProduct

universe u

-- Local instance justification (search instability): expose the standard derived localization
-- only while constructing the module-derived tensor comparison in this file.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.ModuleCat

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

-- Proof strategy: take a finite presentation of `M` over the Noetherian ring and build the
-- standard bounded-above finite-free resolution of its degree-zero derived object.

end CategoryTheory.ModuleCat

namespace DerivedCategory.DerivedCompletion.Tensor

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

-- Local declaration justification (source-local notation): abbreviate the two fixed derived
-- categories used by the completion/tensor comparisons.
local notation "DMod" => DerivedCategory (ModuleCat A)
-- Local declaration justification (source-local notation): distinguish the bounded-above source
-- category from `DMod` without introducing a public notation token.
local notation "DModMinus" => DerivedCategory.Minus (ModuleCat A)

-- Proof strategy: represent `L` by a bounded-above finite-free complex and use closure of
-- derived completeness under finite sums, shifts, cones, and bounded-above limits.

-- Proof strategy: unfold `comparison` and apply the universal factorization equation for
-- `DerivedCompletion.lift`.

-- Proof strategy: resolve `L` by finite-free terms, prove the comparison for each term, and
-- extend through the bounded-above totalization using exactness of derived completion.

-- Proof strategy: unfold `moduleComparison` and specialize
-- `toDerivedCompletion_comp_comparison` to the degree-zero pseudo-coherent object attached to `M`.

-- Proof strategy: apply `comparison_isIso` to `ModuleCat.single0Functor.obj M` using
-- `CategoryTheory.ModuleCat.isPseudoCoherent_of_finite_of_isNoetherian`.

end DerivedCategory.DerivedCompletion.Tensor
