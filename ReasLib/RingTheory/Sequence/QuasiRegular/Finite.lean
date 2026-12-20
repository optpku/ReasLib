/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import ReasLib.RingTheory.Sequence.QuasiRegular.Basic

/-!
# Finite Kernels for Quasi-Regular Comparison Maps

@stack 061Q

The comparison kernel is named independently of localization.  Its canonical
restricted scalar structure and finite-generation theorem are reusable by any
argument that studies quasi-regularity through vanishing of this kernel.
-/

@[expose] public section

noncomputable section

universe u v

namespace RingTheory.Sequence.QuasiRegular

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The polynomial coefficient ring acting on the quasi-regular comparison
map attached to `rs`. -/
@[stacks 061Q "quasi-regular comparison coefficient ring"]
abbrev coefficientRing (rs : List R) :=
  MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs)

end RingTheory.Sequence.QuasiRegular
