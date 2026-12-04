/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FundamentalGroup
public import ReasLib.RingTheory.Henselian.FaithfullyFlat
public import ReasLib.RingTheory.Normal.Local
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Imports for strict Henselization in finite étale theory

This module brings together the finite étale fundamental group, faithful flatness of
Henselization and strict Henselization, and local normality. It also re-exports basic
properties of schemes and the fraction-ring API for localization.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

end AlgebraicGeometry.Scheme.GeometricPoint
