/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.ZMod
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.ZMod
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Etale.FrobeniusStalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback.CommaFinallySmall
public import ReasLib.CategoryTheory.Functor.KanExtension.FinallySmall
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose

/-!
# Geometric fibers of compactifications

For a compactification of a scheme over a field, `geometricFibre` is
the base change of the compactifying scheme to an algebraic closure.
`geometricGaloisMap` gives the self-map of that fiber induced by an
automorphism of the algebraic closure over the base field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {k : Type u} [Field k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The geometric fibre of a compactification after base change to `AlgebraicClosure k`. -/
abbrev geometricFibre {X : SchemeOverField k}
    (P : Compactification.Of (Spec (CommRingCat.of k)) X) : Scheme.{u} :=
  FieldExtension.baseChange k (AlgebraicClosure k) P.obj.right.hom

/-- The geometric fibre is the field-extension base change of the compactification. -/
theorem geometricFibre_eq {X : SchemeOverField k}
    (P : Compactification.Of (Spec (CommRingCat.of k)) X) :
    geometricFibre P =
      FieldExtension.baseChange k (AlgebraicClosure k) P.obj.right.hom := rfl

/-- The Galois automorphism of a compactification after base change to `AlgebraicClosure k`. -/
def geometricGaloisMap {X : SchemeOverField k}
    (P : Compactification.Of (Spec (CommRingCat.of k)) X)
    (σ : Gal(AlgebraicClosure k/k)) :
    FieldExtension.baseChange k (AlgebraicClosure k) P.obj.right.hom ⟶
      FieldExtension.baseChange k (AlgebraicClosure k) P.obj.right.hom :=
  FieldExtension.Galois.map k (AlgebraicClosure k) P.obj.right.hom σ

end AlgebraicGeometry.Scheme.Etale
