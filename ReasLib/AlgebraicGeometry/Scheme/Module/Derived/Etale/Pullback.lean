/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Coherent

/-!
# Étale morphisms and pullback of complexes

This module re-exports étale morphisms and derived pullback on complexes
with quasicoherent cohomology, including exact pullback along open immersions.
It also exposes preservation of coherence for ordinary pullback between
locally Noetherian schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded.CohomologyIn
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.Etale

variable {U X : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived.Etale
