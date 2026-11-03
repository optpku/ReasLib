/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Map
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Determinant lines of short exact rows

This leaf owns the determinant comparison attached to a short exact row of finite projective
modules.  The bundled short-complex API is the canonical owner; the presentation API below is a
thin bridge for ordinary linear maps.

@stack 0FJB
-/

noncomputable section

universe u v w x

open CategoryTheory
open scoped Module.Determinant TensorProduct

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R]
variable {S : ShortComplex (ModuleCat R)}
variable [Module.Finite R S.X₁] [Module.Projective R S.X₁]
variable [Module.Finite R S.X₂] [Module.Projective R S.X₂]
variable [Module.Finite R S.X₃] [Module.Projective R S.X₃]

-- Proof strategy: split the row using projectivity of `S.X₃`, identify `S.X₂` with
-- `S.X₁ × S.X₃`, transport the product determinant equivalence through `mapIso`, and prove
-- uniqueness by tensor-product induction together with the determinant inclusion extensionality.

-- Proof strategy: unfold `determinantTensorIso` and project the defining formula from
-- `Classical.choose_spec (existsUnique_determinantTensorIso hS)`.

-- Proof strategy: compare the two linear equivalences after inclusion into the target exterior
-- algebra; use `mapIso_ι`, functoriality of `ExteriorAlgebra.map`, the three component equations of
-- the short-complex isomorphism, and uniqueness in `existsUnique_determinantTensorIso`.

end CategoryTheory.ShortComplex.ShortExact

namespace Module.Determinant

variable {R : Type u} [CommRing R]
variable {M' : Type v} [AddCommGroup M'] [Module R M']
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {M'' : Type x} [AddCommGroup M''] [Module R M'']

-- Proof strategy: reassociate the composite, cancel each adjacent `ULift.moduleEquiv` inverse
-- pair, and use `hexact.map_eq_zero` for `g.comp f`.

-- Proof strategy: use `ShortComplex.shortExact_iff_exact`; transport injectivity of `f`,
-- surjectivity of `g`, and `hexact` across the three `ULift.moduleEquiv` equivalences.

variable {M' : Type v} [AddCommGroup M'] [Module R M'] [Module.Finite R M']
  [Module.Projective R M']
variable {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]
variable {M'' : Type x} [AddCommGroup M''] [Module R M''] [Module.Finite R M'']
  [Module.Projective R M'']

-- Proof strategy: apply `determinantTensorIso` to `shortComplexOfExact f g hexact`, transport all
-- three determinant lines along the `ULift.moduleEquiv` maps with `mapIso`, and derive the wedge
-- formula from `determinantTensorIso_spec` and functoriality of `ExteriorAlgebra.map`.

-- Proof strategy: unfold `tensorIsoOfExact` and project the formula from
-- `Classical.choose_spec (existsTensorIsoOfExact f g hf hg hexact)`.

end Module.Determinant

end
