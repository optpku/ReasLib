/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import ReasLib.AlgebraicGeometry.Crystalline.Affine
public import ReasLib.AlgebraicGeometry.Crystalline.Thickening
public import ReasLib.RingTheory.Kaehler.DeRham.PadicPolynomial
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Affine space over the residue field of the p-adic integers

This module sets up affine space over `𝔽_p` for crystalline cohomology over
`Spec ℤ_[p]`. It defines the ideal sheaf associated to the principal ideal `(p)`
and the structure morphism from the p-adic base to the spectrum of the integers
localized at `p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Crystalline
open PadicPolynomial

namespace Crystalline.AffineSpace

/-- `S = Spec(ℤ_[p])`. -/
abbrev baseScheme (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of ℤ_[p])

/-- `X = 𝔸^r_{𝔽_p} = Spec(C)`. -/
abbrev affineScheme (p r : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of (coordinateRing p r))

/-- The ideal `(p)` of global functions on `Spec(ℤ_[p])`. -/
def basePrimeIdeal (p : ℕ) [Fact p.Prime] : Ideal Γ(baseScheme p, ⊤) :=
  Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of ℤ_[p])).hom.hom (Ideal.span {(p : ℤ_[p])})

/-- The quasi-coherent ideal sheaf of `(p)` on `Spec(ℤ_[p])`. -/
def baseIdealSheaf (p : ℕ) [Fact p.Prime] : (baseScheme p).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (basePrimeIdeal p)

/-- The structure map `Spec(ℤ_[p]) → Spec(ℤ_(p))` induced by `ℤ_(p) → ℤ_[p]`. -/
def baseStructure (p : ℕ) [Fact p.Prime] :
    baseScheme p ⟶ Spec (CommRingCat.of (ULift.{0} (Int.LocalizationAtPrime p))) :=
  let e : ULift.{0} (Int.LocalizationAtPrime p) ≃+* Int.LocalizationAtPrime p :=
    ULift.ringEquiv
  Spec.map (CommRingCat.ofHom ((PadicInt.fromLocalization p).comp e.toRingHom))

section Cohomology

variable {p : ℕ} [Fact p.Prime] (r : ℕ)
variable (γS : ∀ V : (baseScheme p).affineOpens, DividedPowers ((baseIdealSheaf p).ideal V))
variable (h_compatible : ∀ (V : (baseScheme p).affineOpens) (f : Γ(baseScheme p, V)),
  (γS V).IsDPMorphism (γS ((baseScheme p).affineBasicOpen f))
    ((baseScheme p).presheaf.map (homOfLE ((baseScheme p).basicOpen_le f)).op).hom)
variable (x₀ : affineScheme p r ⟶ (baseIdealSheaf p).subscheme)

end Cohomology

end Crystalline.AffineSpace
