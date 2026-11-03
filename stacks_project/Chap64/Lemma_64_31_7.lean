/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.CompatibleRepresentation
import StacksCheckRecall

/-!
# Switching finite places of an SL(2) representation

An absolutely irreducible continuous `SL(2)` representation of `π₁(X)` over
the completion of a number field at a finite place not above `p` can be
switched to any other such place, up to a finite extension, preserving
geometric-Frobenius characteristic polynomials.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open IsDedekindDomain Matrix NumberField
open scoped MatrixGroups NumberField

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 64.31.7. Switching `l`. Let `E` be a number field, and let
`ρ : etaleFundamentalGroup X.left xbar →ₜ* SL(2, ℓ.adicCompletion E)` be
absolutely irreducible and continuous, where `ℓ` is a finite place of `E` not
lying above `p`. Then for any second finite place `ℓ'` of `E` not lying above
`p` there exists a finite extension of `ℓ'.adicCompletion E` carrying an
absolutely irreducible continuous representation
`ρ' : etaleFundamentalGroup X.left xbar →ₜ* SL(2, μ.adicCompletion E')`
compatible with `ρ` in the sense that the characteristic polynomials of all
geometric Frobenii are the same. -/

end AlgebraicGeometry.SchemeOverField
