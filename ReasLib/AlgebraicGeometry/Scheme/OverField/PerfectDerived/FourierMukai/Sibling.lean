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
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.EssentialImage
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.FourierMukai
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived.Sibling
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Smooth.Regularity

import Mathlib.Tactic.CrossRefAttribute

/-!
# Fourier–Mukai transforms and essential images

This module groups Fourier–Mukai transforms with essential-image and
triangulated functor material for perfect derived categories over a field.
It also re-exports support of module sheaves and the scheme-theoretic
background on properness, dimension, and regularity for smooth schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.SchemeOverField.PerfectDerived

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.PerfectDerived

end AlgebraicGeometry.SchemeOverField.PerfectDerived

end
