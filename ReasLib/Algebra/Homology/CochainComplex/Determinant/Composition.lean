/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Module
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Basic
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of determinant maps for two-term cochain complexes

This leaf owns the source-independent two-term determinant comparison.  The admissibility
predicate records the three degreewise hypotheses used by the Stacks Project, while the
determinant map is the contravariant map on determinant lines.  The chapter entry is therefore a
thin recall of `map_comp` rather than a second chapter-local determinant construction.

@stack 0FJL
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Module.Determinant TensorProduct

universe u v w

namespace CochainComplex.Determinant

variable {R : Type u} [CommRing R]

local notation "Cpx" => CochainComplex (ModuleCat R) ℤ

/-! ## Determinant lines -/

/- The determinant line is the two-term map `det(K⁻¹) → det(K⁰)`. -/
/-- The determinant line of a cochain complex supported in degrees `-1` and `0`. -/
@[stacks 0FJJ "determinant line of a two-term complex",
  stacks 0FJL "determinant line of a two-term complex"]
abbrev line (K : Cpx)
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)] : Type _ :=
  det[R](K.X (-1)) →ₗ[R] det[R](K.X 0)

/-! ## Admissibility -/

-- Proof strategy: evaluate the cochain-map square `a.comm (-1) 0` on `x`;
-- its right-hand side is zero because `x ∈ ker(a⁻¹)`.

-- Proof strategy: compose the two degreewise surjections.  For the kernel
-- differential, prove injectivity by successively applying the injective kernel
-- differentials of `b` and `a`; prove surjectivity by lifting through `b` and
-- correcting the residual kernel term through `a`.

-- Proof strategy: split `f` using projectivity of `N`, identify `M` with the
-- product of `ker f` and `N`, and transport finiteness to the kernel summand.

-- Proof strategy: split the surjection using projectivity of `N`; the resulting
-- idempotent exhibits `ker f` as a direct summand of the projective module `M`.

/-! ## The canonical map -/

-- Proof strategy: unfold `apply`; use additivity of `TensorProduct.map` in the
-- determinant-line map and linearity of the two short-exact comparison maps.

-- Proof strategy: unfold `apply`; move the scalar through `TensorProduct.map`
-- and the two linear-equivalence maps, then use `LinearMap.map_smul`.

-- Proof strategy: package `apply` as the composite Hom-space equivalence induced
-- by `tensorIsoOfExact` in degrees `-1` and `0` and by `mapIso` for the
-- bijective kernel differential; the underlying map of that equivalence is `map`.

-- Proof strategy: unfold `equiv` and use the inverse computation rule for
-- `LinearEquiv.ofBijective`; extensionality reduces the claim to its defining
-- left- and right-inverse equations.

-- Proof strategy: form the kernel short exact rows for `a`, `b`, and `a ≫ b`.
-- Apply `Module.Determinant.tensorIsoOfExact` naturality in both degrees and the
-- `Module.Determinant.SubmoduleTower.commutes` coherence theorem to identify the
-- two tensor routes, then use linear-map extensionality.

end CochainComplex.Determinant

end
