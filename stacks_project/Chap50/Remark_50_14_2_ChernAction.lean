/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle

open AlgebraicGeometry CategoryTheory
open RingedSite.Hom AlgebraicGeometry.Scheme.DeRham.DerivedPushforward

universe u

/- Compatibility checks for the supplied-realization tautological Chern action. -/

#check (AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.chernMapDegree : ℕ → ℤ)

