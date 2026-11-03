/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Resolution
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushed-forward Čech resolutions

A finite affine open cover gives a bounded-below complex on the target of a scheme morphism.
The construction is functorial in a quasicoherent module and carries a canonical comparison to
bounded-below derived pushforward.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.OpenCoverCech

variable {X S : Scheme.{u}} {ι : Type u}

/-- The quotient comparison for the pushforward of bounded-below complexes. -/
noncomputable def pushforwardQuotientIso (f : X ⟶ S) :
    (Scheme.Modules.pushforward f).mapCochainComplexPlus ⋙
        HomotopyCategory.Plus.quotient S.Modules ≅
      HomotopyCategory.Plus.quotient X.Modules ⋙
        (Scheme.Modules.pushforward f).mapHomotopyCategoryPlus :=
  ((HomotopyCategory.Plus.fullyFaithfulι S.Modules).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (CochainComplex.Plus.ι X.Modules)
      ((Scheme.Modules.pushforward f).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).symm)

end AlgebraicGeometry.Scheme.OpenCoverCech
