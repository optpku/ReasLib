/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Module.Reflexive.Counterexample
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteKernel
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Approximation
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Torsion
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.RingTheory.Flatness.LocallyFree

/-!
# A rank-one reflexive sheaf with noninvertible duality behavior

The affine algebraic reflexive-module counterexample gives a coherent rank-one reflexive sheaf
whose internal Hom is not recovered by reflexive dual tensor, and whose tensor with its dual is
not the structure sheaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.ReflexiveCounterexample

variable (k : Type u) [Field k]

/-- The affine scheme associated to the counterexample subalgebra. -/
abbrev scheme : Scheme.{u} :=
  Spec (CommRingCat.of (Module.ReflexiveCounterexample.ring k))

/-- The quasi-coherent sheaf associated to the ambient polynomial module. -/
noncomputable def sheaf : (scheme k).Modules :=
  tilde (Module.ReflexiveCounterexample.ambientModule k)

end AlgebraicGeometry.Scheme.Modules.ReflexiveCounterexample
