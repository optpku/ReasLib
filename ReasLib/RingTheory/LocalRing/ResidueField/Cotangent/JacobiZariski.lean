/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import ReasLib.RingTheory.LocalRing.ResidueField.Cotangent
public import ReasLib.RingTheory.LocalRing.ResidueField.Kaehler
import Mathlib.Tactic.CrossRefAttribute

/-!
# Residue-field Jacobi--Zariski maps

@stack 0DYH

This leaf connects the generic Jacobi--Zariski boundary map to the cotangent
space of a residue field.  It deliberately keeps the maps universe-polymorphic;
the `ModuleCat` row is provided by a separate companion leaf.
-/

@[expose] public section

open Algebra
open IsLocalRing
open KaehlerDifferential
open scoped TensorProduct

universe u v

namespace Algebra.H1Cotangent

namespace ResidueField

noncomputable section

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [IsLocalRing B]

variable (A B)

/-- The first nonzero arrow in the residue-field Jacobi--Zariski sequence. -/
@[stacks 0DYH "residue-field H₁-to-cotangent map"]
noncomputable def toCotangent :
    H1Cotangent A (ResidueField B) →ₗ[ResidueField B] CotangentSpace B :=
  (IsLocalRing.ResidueField.h1CotangentEquiv B).toLinearMap.comp
    (Algebra.H1Cotangent.map A B (ResidueField B) (ResidueField B))

end

end ResidueField

end Algebra.H1Cotangent
