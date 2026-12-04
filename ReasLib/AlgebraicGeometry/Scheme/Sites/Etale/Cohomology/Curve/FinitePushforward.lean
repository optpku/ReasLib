/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FinitePushforward

/-!
# Finite morphisms and the étale cohomology of curves

This module re-exports direct image for abelian sheaves on small étale sites
and the prerequisites for studying it along finite morphisms, including
geometric fibers, stalks, and higher direct images. It also exports the curve
cohomology predicates for vanishing and finiteness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Etale.CurveCohomology

noncomputable section

universe u

