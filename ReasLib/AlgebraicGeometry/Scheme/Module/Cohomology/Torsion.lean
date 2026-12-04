/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Boundary
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.RingTheory.Normal.Nagata
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Torsion and cohomology for zero schemes

This module re-exports module torsion, scheme cohomology, and the closed zero
scheme cut out by a global section of an invertible sheaf. It also brings in
normal schemes, normal local and Nagata rings, and modifications, which are
proper birational morphisms between integral schemes.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.PrincipalZero

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

variable [IsLocalRing A] [NagataRing A] [_root_.IsNormalRing A]

end AlgebraicGeometry.Scheme.Hom.PrincipalZero
