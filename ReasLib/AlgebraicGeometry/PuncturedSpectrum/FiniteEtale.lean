/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import Mathlib.RingTheory.Etale.Finite
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.RingTheory.Depth
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.PrincipalQuotient
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Henselian

/-!
# Finite étale covers of punctured spectra

This module re-exports the category of finite étale schemes over a base, finite
étale algebras, and the infrastructure for restricting covers to punctured
spectra, including those of principal quotients. It also brings together scheme
global sections, module depth, annihilation by powers of an ideal, local
cohomology, and Henselian rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry ENat

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.PuncturedSpectrum

open IsLocalRing

noncomputable section

end

end AlgebraicGeometry.PuncturedSpectrum
