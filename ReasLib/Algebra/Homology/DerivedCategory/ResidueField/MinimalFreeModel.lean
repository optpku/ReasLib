/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
import Mathlib.Tactic.CrossRefAttribute

/-!
# Minimal free models over a local ring

The residue-field homology of a pseudo-coherent derived module determines a bounded-above free
model degree by degree, and that model is unique up to an isomorphism of complexes.

@stack 0BCC
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ComplexShape
open IsLocalRing
open scoped DerivedTensorWithAlgebra

universe u

-- Local instance justification (instance diamond): use the standard derived-category model only
-- for the minimal free-model construction.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.DerivedCategory.ResidueField

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- The object property of finite free `R`-modules used by a minimal free model. -/
@[stacks 0BCC "Finite free module property"]
abbrev finiteFree : ObjectProperty (ModuleCat R) :=
  fun M => Module.Free R M ∧ Module.Finite R M

/-- Bounded-above cochain complexes of finite free `R`-modules. -/
@[stacks 0BCC "Bounded-above finite free complexes"]
abbrev BoundedFiniteFree := CochainComplex.Minus.TermsIn (finiteFree R)

end CategoryTheory.DerivedCategory.ResidueField
