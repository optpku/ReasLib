/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.CategoryTheory.Homology.DoubleComplex.ProductTotal
public import ReasLib.CategoryTheory.Filtration.Complex.Definition
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors
public import ReasLib.CategoryTheory.Filtration.Preadditive

/-!
# The product-tail filtration of a double complex

The decreasing filtration on the product total retains the antidiagonal entries whose
horizontal degree is at least the filtration index.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open scoped HomologicalComplex₂

noncomputable section

universe v u

namespace HomologicalComplex₂.ProductTotal

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- The product `∏_{p+q=n, p ≥ i} A^{p,q}`. -/
def tail
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n i : ℤ) :
    C :=
  ∏ᶜ fun p : {p : ℤ // i ≤ p} ↦ (K.X p.1).X (n - p.1)

/-- Projection from the product onto a retained bidegree. -/
def tail_π
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n i : ℤ) (p : {p : ℤ // i ≤ p}) :
    tail K n i ⟶ (K.X p.1).X (n - p.1) :=
  Pi.π (fun q : {q : ℤ // i ≤ q} ↦ (K.X q.1).X (n - q.1)) p

/-- The complementary product of discarded antidiagonal summands `p < i`. -/
def complement
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n i : ℤ) :
    C :=
  ∏ᶜ fun p : {p : ℤ // p < i} ↦ (K.X p.1).X (n - p.1)

/-- The canonical map `Tot^n_π(A) ⟶ ∏_{p+q=n, p < i} A^{p,q}`. -/
def complement_π
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n i : ℤ) :
    (complex K).X n ⟶ complement K n i :=
  Pi.lift fun p ↦
    πOfEq K p.1 (n - p.1)
      ((add_comm p.1 (n - p.1)).trans (sub_add_cancel n p.1))

end HomologicalComplex₂.ProductTotal
