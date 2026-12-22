/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.CodimensionOneRamification
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import Mathlib.Data.Fintype.Shrink
public import ReasLib.CategoryTheory.Galois.Equivalence
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-! The actual open `P¹ − {0,∞}` and its finite covers tame at both boundary DVRs. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial
open AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace MultiplicativeGroupTame

variable (k : Type u) [Field k]

/-- The two-chart intersection, with its actual projective-line boundary. -/
abbrev puncture : (ProjectiveLine.scheme k).Opens :=
  ProjectiveLine.chartX k ⊓ ProjectiveLine.chartY k

abbrev space : Scheme.{u} := (puncture k).toScheme

def structureMap : space k ⟶ Spec (.of k) :=
  (puncture k).ι ≫ ProjectiveLine.toSpec k

/-- The literal Laurent ring generator and its literal inverse. -/
def coordinateUnit : (LaurentPolynomial k)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; exact T_zero
  inv_val := by rw [← T_add]; exact T_zero

/-- The map with homogeneous coordinates `[1:t]`, before restriction to the open. -/
def laurentToProjective : Spec (.of (LaurentPolynomial k)) ⟶ ProjectiveLine.scheme k :=
  AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (C : k →+* LaurentPolynomial k)))
    (fun _ ↦ (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv.hom (T 1)) ≫
      (ProjectiveLine.chartXIso k).inv ≫ (ProjectiveLine.chartX k).ι

end MultiplicativeGroupTame
