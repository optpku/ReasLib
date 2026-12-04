/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total

/-!
# Tor-amplitude tools for base change

This module re-exports derived pullback, relative Tor dimension, and flatness of module
sheaves over a scheme base. It also exposes Tor independence of two schemes over a common
base, defined by Tor independence of their stalk rings over the base stalk at every
pair of points with the same image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TorIndependentBaseChange

variable {X' X S' S : Scheme.{u}}

end AlgebraicGeometry.Scheme.TorIndependentBaseChange
