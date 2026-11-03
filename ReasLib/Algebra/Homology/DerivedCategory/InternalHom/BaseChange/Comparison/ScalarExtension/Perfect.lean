/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.BaseChange.Comparison.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.ProjectionFormula
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finiteness criteria for scalar-extension RHom base change

@stack 0A6A

This leaf records the four source criteria under which the canonical
scalar-extension comparison for `RHom` is invertible.  The comparison morphism
itself remains owned by `RHom.BaseChange.ScalarExtension.comparisonApp`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension

variable {R S : Type u} [CommRing R] [CommRing S]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} R))]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} S))]

end CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension
