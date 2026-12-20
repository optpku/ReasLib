/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Galois automorphisms of field-extension base changes of algebraic spaces

The fibre product `Spec K ×_{Spec k} X` of an algebraic space `X` over a field `k`
carries a canonical action of `Gal(K/k)ᵐᵒᵖ` by automorphisms over `Spec k`, induced
by `Spec(σ) × id`. The construction applies to arbitrary field extensions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FieldExtension

/-- The algebraic space `Spec K` over `Spec k` associated to a field extension `K/k`. -/
abbrev specOver (k K : Type u) [Field k] [Field K] [Algebra k K] :
    AlgebraicSpace (Spec (CommRingCat.of k)) :=
  ofOver (Over.mk (AlgebraicGeometry.FieldExtension.specMap k K))

namespace Galois

/-- The endomorphism of `Spec K` over `Spec k` induced by a `k`-automorphism of `K`. -/
def specAut (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Gal(K/k)) :
    specOver k K ⟶ specOver k K :=
  ofOverHomMk (AlgebraicGeometry.FieldExtension.Galois.baseAut k K σ)
    (AlgebraicGeometry.FieldExtension.Galois.baseAut_over k K σ)

/-- `specAut σ` is the algebraic-space morphism over `Spec k` induced by `Spec(σ)`. -/
theorem specAut_eq (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Gal(K/k)) :
    specAut k K σ =
      ofOverHomMk (AlgebraicGeometry.FieldExtension.Galois.baseAut k K σ)
        (AlgebraicGeometry.FieldExtension.Galois.baseAut_over k K σ) := rfl

end Galois

end AlgebraicGeometry.AlgebraicSpace.FieldExtension
