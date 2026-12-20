/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Functor
public import ReasLib.RingTheory.Localization.BasicOpen
public import ReasLib.Topology.Sheaves.Basis.Comparison
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Localized Ext on an affine scheme

This file constructs the presheaf of shifted derived morphisms after localization on
principal opens and its associated sheaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.InternalHom

/-- Ring elements regarded as a presentation of the principal-open basis, ordered by inclusion
of their associated principal opens. -/
def PrincipalOpenIndex (A : Type u) := A

namespace PrincipalOpenIndex

/-- A ring element as an object of the presented principal-open basis. -/
def of {A : Type u} (f : A) : PrincipalOpenIndex A := f

/-- The ring element presenting a principal-open basis object. -/
def element {A : Type u} (f : PrincipalOpenIndex A) : A := f

end PrincipalOpenIndex

end AlgebraicGeometry.Scheme.ModuleDerived.InternalHom
