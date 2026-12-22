/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Geometric
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import Mathlib.Data.Fintype.Shrink
public import ReasLib.CategoryTheory.Galois.Equivalence
public import ReasLib.CategoryTheory.Galois.Functoriality
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# Fundamental-group maps for a scheme over a field

Geometric base change belongs to `FieldExtension.Geometric`. This module
owns the induced point maps and continuous fundamental-group homomorphisms.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- The image in `X` of a geometric point of the algebraic-closure base change. -/
noncomputable def arithmeticPoint {k : Type u} [Field k] (X : SchemeOverField k)
    (xbar : GeometricPoint (geometricBaseChange X)) : GeometricPoint X.left :=
  xbar.map (geometricToArithmeticHom X)

/-- The image in `Spec k` of a geometric point of a scheme over `k`. -/
noncomputable def galoisPoint {k : Type u} [Field k] (X : SchemeOverField k)
    (ybar : GeometricPoint X.left) : GeometricPoint (Spec (CommRingCat.of k)) :=
  ybar.map X.hom

end AlgebraicGeometry.SchemeOverField
