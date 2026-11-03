/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.RestrictedPowerSeries

/-!
# Restricted-power-series presentations and their Jacobian complexes

Presentations `B = A{x_ι} / J` of an `A`-algebra as a quotient of a
restricted power series ring, together with the two-term Jacobian complex
`(J / J² ⟶ ⊕ᵢ B dx_i)`.
-/

@[expose] public section

open Algebra.Extension
open CategoryTheory
open RestrictedPowerSeries

noncomputable section

universe u

namespace Algebra.NaiveCotangent.Restricted

namespace Presentation

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CommRing B] [Algebra A B]
variable {ι : Type u}

end Presentation

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsLinearTopology A A]
variable {ι : Type u}
variable {B : Type u} [CommRing B] [Algebra A B]

namespace Presentation

variable {ι' ι'' : Type u}

namespace Hom

end Hom

end Presentation

variable {ι' : Type u}

end Algebra.NaiveCotangent.Restricted
