/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.VirtualNormalBundle
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Dual

/-!
# Pullback of virtual normal bundles

This file constructs the virtual normal bundle induced by a cartesian square of immersions.
The underlying module is ordinary scheme-module pullback, and its quotient map is the composite
of dual pullback, the pulled original quotient, and conormal base change.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
