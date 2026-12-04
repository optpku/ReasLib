/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.PullbackTensor
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.Sibling

/-!
# Automorphisms of perfect derived categories

This module collects the pullback and tensor constructions used to study
autoequivalences of perfect derived categories over a field. It also re-exports
coherent module and triangulated functor infrastructure, along with the
geometric notions of support, regularity, properness, and Krull dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.PerfectDerived

end AlgebraicGeometry.SchemeOverField.PerfectDerived

end
