/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.ShortExact
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants of submodule towers

For submodules `K ≤ L ≤ M`, the quotient rows determine four canonical determinant
comparisons. This file exposes the quotient-row maps independently of determinants, the
finite-projective propagation needed by the comparisons, and the coherence of the resulting
determinant square.

@stack 0FJD
-/

@[expose] public section

noncomputable section

universe u v

open scoped Module.Determinant TensorProduct

namespace Module.Projective

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

-- Proof strategy: split `N.mkQ` using projectivity of `M ⧸ N`; combine the section with
-- `N.subtype` to identify `M` with `N × (M ⧸ N)`, then transport projectivity across this
-- equivalence and the product instance.

end Module.Projective

namespace Submodule.Tower

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

-- Proof strategy: use `Submodule.exact_subtype_mkQ` for `K.submoduleOf L` and identify its subtype
-- map with `Submodule.inclusion hKL` by extensionality.

-- Proof strategy: unfold membership in `submoduleOf` and `comap`; the required membership is the
-- first component of the subtype witness.

-- Proof strategy: intro an element of `K`, simplify membership in the identity comap, and apply
-- `hKL`.

-- Proof strategy: unfold `quotientInclusion` and apply the computation rule for `Submodule.mapQ`;
-- the subtype map sends `x` to its underlying element of `M`.

-- Proof strategy: unfold `quotientProjection`, apply the computation rule for `Submodule.mapQ`,
-- and simplify `LinearMap.id_apply`.

-- Proof strategy: use quotient induction on a representative `x : L`; if its image in `M ⧸ K`
-- vanishes, the quotient-kernel criterion puts `x` in `K.submoduleOf L`, hence its original class
-- is zero.

-- Proof strategy: lift a target class with `L.mkQ_surjective`, represent it by `x : M`, and use
-- `quotientProjection_mkQ` on the class `K.mkQ x`.

-- Proof strategy: prove both inclusions between the range and kernel using quotient induction;
-- the forward inclusion follows from the representative formulas, while the reverse inclusion
-- lifts a kernel representative lying in `L` through `quotientInclusion`.

-- Proof strategy: apply the standard finite-module extension theorem to the surjection
-- `(K.submoduleOf L).mkQ`, whose kernel is the finite submodule identified with `K` by
-- `Submodule.inclusion hKL` and `exact_inclusion_mkQ`.

-- Proof strategy: transfer projectivity from `K` to `K.submoduleOf L` along the canonical linear
-- equivalence and apply `Module.Projective.of_submodule_quotient` to that submodule of `L`.

-- Proof strategy: first obtain `Module.Finite R L` from `finiteMiddle`, then apply the finite
-- extension theorem to the canonical exact row `L → M → M ⧸ L`.

-- Proof strategy: obtain projectivity of `L` from `projectiveMiddle`, then apply
-- `Module.Projective.of_submodule_quotient` to the submodule `L ≤ M`.

-- Proof strategy: apply the finite-module extension theorem to the exact quotient row using
-- `quotientInclusion_injective`, `quotientProjection_surjective`, and
-- `exact_quotientInclusion_quotientProjection`.

-- Proof strategy: identify the range of `quotientInclusion` with a submodule linearly equivalent
-- to `L ⧸ K`, identify its quotient with `M ⧸ L` using exactness and surjectivity, and apply
-- `Module.Projective.of_submodule_quotient`.

end Submodule.Tower

namespace Module.Determinant.SubmoduleTower

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable (K L : Submodule R M) (hKL : K ≤ L)
variable [Module.Finite R K] [Module.Projective R K]
variable [Module.Finite R (L ⧸ K.submoduleOf L)]
variable [Module.Projective R (L ⧸ K.submoduleOf L)]
variable [Module.Finite R (M ⧸ L)] [Module.Projective R (M ⧸ L)]

-- Proof strategy: use tensor-product induction and `Module.Determinant.hom_ext`; choose exterior
-- lifts of the two quotient determinant factors, expand the four `tensorIsoOfExact_spec` formulas,
-- and finish by associativity of exterior multiplication and the representative formulas for the
-- quotient-row maps.

-- Proof strategy: apply `LinearMap.congr_fun (commutes K L hKL)` to the displayed pure tensor.

end Module.Determinant.SubmoduleTower

end
