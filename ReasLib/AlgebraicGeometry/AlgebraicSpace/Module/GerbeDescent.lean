/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood
public import ReasLib.CategoryTheory.Fibered.Gerbe.Basic
public import ReasLib.CategoryTheory.Sites.Module.LocalActionDescent
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Scalar descent on the additive sheaf of a gerbe

The index presheaf consists of actual fiberwise isomorphism classes of the gerbe. Its local
terminal property permits descent of specified local scalar operations. Restriction to the
small étale site keeps the additive sections of the given global sheaf.
-/

@[expose] public section

open CategoryTheory Opposite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.GerbeModuleDescent

variable {S : Scheme.{u}} (W : AlgebraicSpace S)
variable {D : Type (u + 1)} [Category.{u + 1} D]
variable (p : D ⥤ spacesEtaleSite W) 

section LocalComparisons

end LocalComparisons

end AlgebraicGeometry.AlgebraicSpace.GerbeModuleDescent
