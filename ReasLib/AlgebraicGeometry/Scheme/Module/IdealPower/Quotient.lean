/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.IdealPower.ModuleCat
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Comparison
public import ReasLib.LinearAlgebra.Quotient.Representative

/-!
# Quotient Hom-to-sections comparison over an affine ideal complement

This is the quotient counterpart of the Hom comparison API.  It uses the
canonical ideal-power torsion quotients and keeps an explicit finite generating
family available for applications that already carry cover data.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry PrimeSpectrum
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- The quotient class evaluated by a stage Hom map at the powered generator `fᵢ^n`. -/
noncomputable def idealPowerQuotientHomLocalClassUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerQuotientHom M n) (i : G.Index) :
    M ⧸ I.powerAnnihilatedSubmodule M n :=
  φ ⟨(G.generator i) ^ n, Ideal.pow_mem_pow (G.generator_mem i) n⟩

/-- The chosen numerator used by the quotient-Hom local section represents the prescribed quotient
class.  Downstream proofs should use this specification rather than unfold the choice. -/
noncomputable def idealPowerQuotientHomLocalRepresentativeUsing
    (G : I.FiniteGeneratingFamily) (M : ModuleCat A) (n : ℕ)
    (φ : I.powerQuotientHom M n) (i : G.Index) : M :=
  Submodule.quotientRepresentative
    (I.powerAnnihilatedSubmodule M n)
    (idealPowerQuotientHomLocalClassUsing G M n φ i)

/-- The local section on the `i`-th basic open associated to a map
`I^n →ₗ[A] M / M_n`, using an explicit finite generating family of `I`. -/
noncomputable def idealPowerQuotientHomLocalSectionUsing (G : I.FiniteGeneratingFamily)
    (M : ModuleCat A) (n : ℕ) (φ : I.powerQuotientHom M n) (i : G.Index) :
    ((tildePresheaf M).obj (Opposite.op (G.basicOpen i)) : Type u) :=
  tildeBasicOpenPowerSection M (G.generator i) n
    (idealPowerQuotientHomLocalRepresentativeUsing G M n φ i)

end AlgebraicGeometry.Scheme.Modules

