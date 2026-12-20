/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ResidueField
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Over.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.OpenRestriction.Completion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Conditions
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Bivariant classes of virtual normal bundles

A compatible assignment of completed virtual-normal classes to closed immersions extends to
immersions by composing with degree-zero flat pullback along the open part of a closed-open
factorization.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

/-- A scheme morphism over `S`, with its source structure map recorded explicitly. -/
def overHom {S Z X : Scheme.{u}} (q : Z ⟶ S) (p : X ⟶ S) (i : Z ⟶ X)
    (hi : i ≫ p = q) : Over.mk q ⟶ Over.mk p :=
  Over.homMk i hi

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom.VirtualNormalBundle

/-- The canonical isomorphism identifying `Over.mk X.hom` with `X`. -/
def overMkIso {S : Scheme.{u}} (X : Over S) : Over.mk X.hom ≅ X :=
  Over.isoMk (Iso.refl X.left) (Category.id_comp X.hom)

end AlgebraicGeometry.BivariantClass
