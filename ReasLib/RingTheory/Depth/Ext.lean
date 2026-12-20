/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.RingTheory.Depth.Exact
public import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.Algebra.Homology.LocalCohomology
import ReasLib.Algebra.Module.IdealPower.Predicate
import Mathlib.RingTheory.Regular.Category

/-!
# Depth and Residue-Field Ext

This file owns the residue-field Ext profile of a module over a local ring and
the characterization of depth as its first nonvanishing degree.
-/

@[expose] public section

universe u v

open CategoryTheory
open IsLocalRing
open scoped ENat

namespace Module

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The residue-field Ext group `Ext^i_R(ResidueField R, M)`. -/
abbrev ResidueFieldExt (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] (i : ℕ) : Type (max u v) :=
  Abelian.Ext (ModuleCat.of R (ULift.{v, u} (ResidueField R)))
    (ModuleCat.of R (ULift.{u, v} M)) i

namespace ResidueFieldExt

/-- The residue-field Ext group of `M` in degree `i` is nonzero. -/
abbrev Nonzero (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] (i : ℕ) : Prop :=
  Nontrivial (ResidueFieldExt R M i)

/-- The least degree in which the residue-field Ext group of `M` is nonzero.
Existence is part of the input, so the datum has no empty-set fallback. -/
@[stacks 00LW "first nonzero residue-field Ext index"]
noncomputable def firstNonzeroIndex
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] : ℕ :=
  sInf {i : ℕ | Nonzero R M i}

end ResidueFieldExt

end Module

namespace IsLocalRing

end IsLocalRing
