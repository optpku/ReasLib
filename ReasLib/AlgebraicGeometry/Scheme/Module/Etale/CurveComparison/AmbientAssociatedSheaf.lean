/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AssociatedSheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.Finiteness.Basic
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Acyclicity

/-!
# Inputs for ambient associated étale sheaves

This module re-exports the associated sheaf construction on the small étale
site and acyclicity results for modules with open stabilizers. It also collects
site limits, skyscraper sheaves at points of a site, open subgroups, quotient
group actions, and ring finiteness.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.AmbientAssociatedSheaf

variable {X : Scheme.{u}} (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [ConnectedSpace X] (xbar : GeometricPoint X)
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

variable {Λ xbar}

end AlgebraicGeometry.Scheme.AmbientAssociatedSheaf

namespace AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
variable {X : Scheme.{u}} (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable [ConnectedSpace X] (xbar : GeometricPoint X)
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

end AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
