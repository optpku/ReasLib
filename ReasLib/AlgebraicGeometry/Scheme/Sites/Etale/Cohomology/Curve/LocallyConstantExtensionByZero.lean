/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.ZModModule
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.ReducedExtensionByZero
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Connected.Basic

/-!
# Locally constant étale coefficients and extension by zero on curves

This module re-exports local constancy on a site, expressed by covers
on which the sheaf is isomorphic to a constant sheaf. It brings this
interface together with the extension-by-zero imports for modular
coefficients and reduced schemes, and with finiteness and connectedness
conditions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.CurveCohomology

end AlgebraicGeometry.Scheme.Etale.CurveCohomology
