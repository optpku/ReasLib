/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Transitivity
public import ReasLib.AlgebraicGeometry.BivariantClass.FiniteSum

/-!
# Imports for composition of virtual normal bundles

This module re-exports the closed-immersion module for virtual normal
bundles and the transitivity module for conormal sheaves of successive
immersions. It also re-exports the imports for finite sums of bivariant
classes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

open Hom.Conormal.Transitivity

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
