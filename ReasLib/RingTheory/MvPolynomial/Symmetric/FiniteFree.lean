/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import ReasLib.RingTheory.FiniteFree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Freeness of the Elementary-Symmetric Extension

The canonical fundamental-theorem map identifies a polynomial coefficient ring with the symmetric
subalgebra.  Composing it with the subalgebra inclusion gives the elementary-symmetric extension;
the finite-free property is stated at the ring-map level so downstream users need no theorem-local
`Algebra` construction.
-/

@[expose] public section

universe u v

namespace MvPolynomial.ElementarySymmetric

/-- The elementary-symmetric coefficient map for a finite variable type. -/
@[stacks 00SR "elementary-symmetric coefficient map"]
noncomputable def algHom (R : Type u) (σ : Type v) [CommRing R] [Fintype σ] :
    MvPolynomial (Fin (Fintype.card σ)) R →ₐ[R] MvPolynomial σ R :=
  (symmetricSubalgebra σ R).val.comp
    (esymmAlgHom σ R (Fintype.card σ))

/-- The elementary-symmetric extension with the canonical finite index type. -/
@[stacks 00SR "Fin-indexed elementary-symmetric coefficient map"]
noncomputable def algHomFin (R : Type u) (n : ℕ) [CommRing R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  (symmetricSubalgebra (Fin n) R).val.comp
    (esymmAlgHom (Fin n) R n)

end MvPolynomial.ElementarySymmetric
