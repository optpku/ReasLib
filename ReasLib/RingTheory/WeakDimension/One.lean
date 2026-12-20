/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Flat.Tensor
public import ReasLib.RingTheory.Valuation.Locally
public import ReasLib.Algebra.Category.ModuleCat.FlatResolution
public import ReasLib.RingTheory.GlobalDimension.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weak dimension at most one

This leaf owns the reusable characterizations of weak dimension at most one.  The individual
consequences accompany the aggregate `List.TFAE`, so downstream developments do not have to
reconstruct paths through a five-clause equivalence or install temporary instances.
@stack 092S
-/

@[expose] public section

open CategoryTheory

universe u v

namespace HasWeakDimensionLE

variable {R : Type u} [CommRing R]

private theorem flat_submodule_of_fg_ideals_flat
    (h : ∀ I : Ideal R, I.FG → Module.Flat R I)
    {M : Type v} [AddCommMonoid M] [Module R M]
    (hM : Module.Flat R M) (N : Submodule R M) : Module.Flat R N := by
  letI := Module.addCommMonoidToAddCommGroup R (M := M)
  letI := hM
  apply Module.Flat.iff_rTensor_injective.mpr
  intro I hI
  letI := h I hI
  apply Function.Injective.of_comp (f := N.subtype.lTensor R)
  change Function.Injective ((N.subtype.lTensor R).comp (I.subtype.rTensor N))
  rw [LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.coe_comp]
  exact (Module.Flat.rTensor_preserves_injective_linearMap I.subtype
    Subtype.val_injective).comp
    (Module.Flat.lTensor_preserves_injective_linearMap N.subtype Subtype.val_injective)

end HasWeakDimensionLE
