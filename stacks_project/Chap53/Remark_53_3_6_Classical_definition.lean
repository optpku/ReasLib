/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LinearEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LinearSystem
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LinearSubsystem
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LinearSeries

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/- Remark 53.3.6 (Classical definition) (1): two effective Cartier divisors are linearly
equivalent when their associated invertible modules are isomorphic. -/

/- Remark 53.3.6 (Classical definition) (2): on a smooth projective curve over an
algebraically closed field, linear equivalence is equality of the associated Picard classes. -/

/- Remark 53.3.6 (Classical definition) (3): equivalently, two effective Cartier divisors
on the smooth projective curve are linearly equivalent exactly when their associated Picard
classes have the same image in the Weil divisor class group `Cl(X)`. -/

/- Remark 53.3.6 (Classical definition) (4): the complete linear system of an effective
Cartier divisor `D` consists precisely of the effective Cartier divisors linearly equivalent
to `D`. -/

/- Remark 53.3.6 (Classical definition) (5): the natural scheme structure on `|D|` is the
scheme-theoretic fibre of the Abel map `γ_d` over the Picard point represented by `𝒪_X(D)`. -/

/- Remark 53.3.6 (Classical definition) (6): the effective divisors in `|D|` are exactly
the `k`-rational Hilbert points lying in the Abel-map fibre over `𝒪_X(D)`. -/

/- Remark 53.3.6 (Classical definition) (7): canonically, the complete-linear-system scheme
is `P(H⁰(X, 𝒪_X(D))ᵐᵒᵈᵘˡᵉ-ᵈᵘᵃˡ)`. -/

/- Remark 53.3.6 (Classical definition) (8): if `m` is the dimension of `|D|`, then
`m + 1 = Module.finrank k (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf)`. -/

/- Remark 53.3.6 (Classical definition) (9): the complete-linear-system scheme is
isomorphic to projective `m`-space when the section-space dimension is `m + 1`. -/

/- Remark 53.3.6 (Classical definition) (10): a subspace
`V ⊆ H⁰(X, 𝒪_X(D))` determines the projective linear subsystem `P(Vᵐᵒᵈᵘˡᵉ-ᵈᵘᵃˡ)`. -/

/- Remark 53.3.6 (Classical definition) (11): the subspace `V` has a concrete inclusion into
`|D|`, obtained from its projective-model inclusion through the canonical isomorphism. -/

/- Remark 53.3.6 (Classical definition) (12): the projective subsystem determined by `V`
is a closed subvariety of the complete linear system `|D|`. -/

/- Remark 53.3.6 (Classical definition) (13): the image of the subsystem determined by `V`
is cut out by the degree-one linear functionals vanishing on `V`. -/

/- Remark 53.3.6 (Classical definition) (14): in finite dimension, linear subsystems and
spaces of degree-one equations are equivalently described by section subspaces `V`. -/

/- Remark 53.3.6 (Classical definition) (15): a nonempty projective subsystem has geometric
dimension `r` exactly when its section subspace `V` has dimension `r + 1`. -/

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.LinearSeries

open Scheme Scheme.IdealSheafData

/- Remark 53.3.6 (Classical definition) (16): an effective Cartier divisor `D` of degree `d`
together with an `(r + 1)`-dimensional subspace `V ⊆ H⁰(X, 𝒪_X(D))` gives the corresponding
linear series `(𝒪_X(D), V)` of degree `d` and dimension `r`. -/

end AlgebraicGeometry.LinearSeries
