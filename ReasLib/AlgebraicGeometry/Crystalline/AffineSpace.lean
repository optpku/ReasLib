/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.PadicBase
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import ReasLib.AlgebraicGeometry.Crystalline.Affine
public import ReasLib.RingTheory.Kaehler.DeRham.PadicPolynomial
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Affine space over the residue field of the p-adic integers

This module sets up affine space over `𝔽_p` for crystalline cohomology over
`Spec ℤ_[p]`. It defines the ideal sheaf associated to the principal ideal `(p)`
and uses the shared structure morphism `Crystalline.padicBaseStructure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Crystalline
open PadicPolynomial

namespace Crystalline.AffineSpace

/-- `X = 𝔸^r_{𝔽_p} = Spec(C)`. -/
abbrev affineScheme (p r : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of (coordinateRing p r))

/-- The ideal `(p)` of global functions on `Spec(ℤ_[p])`. -/
def basePrimeIdeal (p : ℕ) [Fact p.Prime] : Ideal Γ(padicBase p, ⊤) :=
  Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of ℤ_[p])).hom.hom (Ideal.span {(p : ℤ_[p])})

/-- The quasi-coherent ideal sheaf of `(p)` on `Spec(ℤ_[p])`. -/
def baseIdealSheaf (p : ℕ) [Fact p.Prime] : (padicBase p).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (basePrimeIdeal p)

section Cohomology

variable {p : ℕ} [Fact p.Prime] (r : ℕ)
variable (γS : ∀ V : (padicBase p).affineOpens, DividedPowers ((baseIdealSheaf p).ideal V))
variable (h_compatible : ∀ (V : (padicBase p).affineOpens) (f : Γ(padicBase p, V)),
  (γS V).IsDPMorphism (γS ((padicBase p).affineBasicOpen f))
    ((padicBase p).presheaf.map (homOfLE ((padicBase p).basicOpen_le f)).op).hom)
variable (x₀ : affineScheme p r ⟶ (baseIdealSheaf p).subscheme)

end Cohomology

end Crystalline.AffineSpace
