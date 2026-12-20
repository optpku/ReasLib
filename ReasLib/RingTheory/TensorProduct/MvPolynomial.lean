/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.Surjective

/-!
# Tensor Base Change of Multivariate Polynomial Maps

This leaf gives the canonical polynomial map obtained by tensoring a
polynomial presentation with a second base algebra.  It keeps the concrete
map, its algebraic square, and its kernel and spectrum consequences together
without attaching them to a particular chapter or a finite variable type.
-/

@[expose] public section

universe u v w x

open scoped TensorProduct

namespace MvPolynomial.AlgHom

-- The right tensor algebra is used only to state the comparison square.  It is not global:
-- Mathlib deliberately avoids the resulting tensor-product instance diamond.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The polynomial map obtained by tensoring a polynomial `R`-algebra map with the `R`-algebra
`T`. -/
@[stacks 00P4 "polynomial-presentation tensor-base-change support"]
noncomputable def baseChange
    {R : Type u} {T : Type v} {S : Type w} {σ : Type x}
    [CommRing R] [CommRing T] [CommRing S]
    [Algebra R T] [Algebra R S]
    (π : MvPolynomial σ R →ₐ[R] S) :
    MvPolynomial σ T →ₐ[T] T ⊗[R] S :=
  (Algebra.TensorProduct.map (AlgHom.id T T) π).comp
    (MvPolynomial.algebraTensorAlgEquiv R T).symm.toAlgHom

end MvPolynomial.AlgHom
