/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle
public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricAlgebra.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Construction
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import ReasLib.AlgebraicGeometry.BivariantClass.GysinAtInfinity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Dualizable
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.CategoryTheory.GradedObject.Total.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.AssociatedGraded
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Conormal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Dualizable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

/-!
# The open factor of an immersion over a base

Given an immersion of schemes over `S`, `coborderOpen` expresses the open
inclusion of its coborder range as a morphism over `S`. This is the open leg
of the factorization of an immersion through a closed immersion into an open
subscheme of its target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle

/-- The open coborder factor of an immersion, as a morphism over `S`. -/
noncomputable abbrev coborderOpen
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) [IsImmersion f.left] :
    Over.mk (f.left.coborderRange.ι ≫ Y.hom) ⟶ Over.mk Y.hom :=
  overHom (f.left.coborderRange.ι ≫ Y.hom) Y.hom f.left.coborderRange.ι rfl

end AlgebraicGeometry.BivariantClass
