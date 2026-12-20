/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.TensorAction
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Geometry
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratedSubobject

/-! Canonical geometric homogeneous pieces and their comparison morphisms.
No caller-supplied grading, multiplication or restriction map is accepted. -/

/-!
## Homogeneous generators for punctured line bundles

For the weight decomposition of differential forms, this module records the local data
for a basic form of degree `p` and weight `n`. Given a scheme morphism `q : Y ⟶ X`
and prescribed homogeneous subsets of sections on inverse-image opens,
`HomogeneousGenerator` packages an open of `X` and `p + 1` functions on its inverse
image whose individual weights sum to `n`. The module also defines pullback of a
coefficient section along `q` to that inverse-image open.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)

/-- Pullback of a coefficient, with its actual inverse-image open made explicit. -/
def coefficientPullback {Y : Scheme.{u}} (q : Y ⟶ X) (U : X.Opens)
    (a : X.presheaf.obj (op U)) : Y.presheaf.obj (op (q ⁻¹ᵁ U)) :=
  q.c.app (op U) a

/-- All local basic forms with homogeneous factors whose weights sum to `n`.
The functions are data; the degree certificates do not choose any form or map. -/
def HomogeneousGenerator {Y : Scheme.{u}} (q : Y ⟶ X)
    (W : ∀ U : X.Opens, ℤ → Set (Y.presheaf.obj (op (q ⁻¹ᵁ U))))
    (p : ℕ) (n : ℤ) :=
  Σ U : X.Opens, {b : Fin (p + 1) → Y.presheaf.obj (op (q ⁻¹ᵁ U)) //
    ∃ d : Fin (p + 1) → ℤ, (∀ i, b i ∈ W U (d i)) ∧ ∑ i, d i = n}

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

end

end

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
