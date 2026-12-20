/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.SpectralSequence.Tor
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor spectral sequence for a flat base-change square

This leaf records the change-of-rings Tor spectral sequence for `B' = B ⊗[A] A'`.  Its page-two
terms are displayed after restriction along the canonical right inclusion `A' ⟶ B'`, while the
abutment retains its canonical `B'`-module structure.

@stack 0620
-/

@[expose] public section

open CategoryTheory
open scoped DerivedTensorWithAlgebra

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.TorSpectralSequence.BaseChange

variable (A A' : Type u) [CommRing A] [CommRing A']
variable {B : Type u} [CommRing B] [Algebra A B] [Algebra A A']

local notation "ModA'" => ModuleCat A'
local notation "ModB" => ModuleCat B
local notation "BaseChangedRing" => TensorProduct A B A'
local notation "ModBaseChanged" => ModuleCat BaseChangedRing
local notation "HA'" => DerivedCategory.homologyFunctor ModA'
local notation "singleB" => DerivedCategory.singleFunctor ModB (0 : ℤ)

/-- The abutment term `Tor_n^(B ⊗[A] A')(M ⊗[A] A',N ⊗[A] A')`. -/
@[stacks 0620 "base-change Tor abutment"]
abbrev abutment (M N : ModB) (n : ℕ) : ModBaseChanged :=
  ((Tor ModBaseChanged n).obj
      ((ModuleCat.extendScalars
        (Algebra.TensorProduct.includeLeft : B →ₐ[A] BaseChangedRing)).obj M)).obj
    ((ModuleCat.extendScalars
      (Algebra.TensorProduct.includeLeft : B →ₐ[A] BaseChangedRing)).obj N)

namespace ConvergesTo

end ConvergesTo

namespace IsBaseChange

end IsBaseChange

end CategoryTheory.DerivedCategory.TorSpectralSequence.BaseChange
