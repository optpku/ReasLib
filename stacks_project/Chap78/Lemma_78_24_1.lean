/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Descent

/-!
# Explicit description of objects of a quotient stack

This file records the six clauses of Lemma 78.24.1: fibre objects of `[U/R]` are fppf-locally
in the image of `π`, the overlap isomorphisms are `π(r_ij)`, the resulting `(u_i, r_ij)` is a
`[U/R]`-descent datum, every such datum is effective, fibre morphisms biject with morphisms of
descent data, and the correspondence is compatible with refinements.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace GroupoidAlgebraicSpace Limits

open CategoryTheory.Functor

noncomputable section

universe u

/- Lemma 78.24.1 (1). Assume `B → S` and `(U, R, s, t, c)` are as in Definition 78.20.1 (1),
and let `π : 𝒮_U ⟶ [U/R]` be as in Lemma 78.20.2. Let `T` be a scheme over `S`. For every
object `x` of the fibre category `[U/R]_T` there exists an fppf covering `{f_i : T_i ⟶ T}`
such that `f_i^* x ≅ π(u_i)` for some `u_i ∈ U(T_i)`. -/

/- Lemma 78.24.1 (2). In the situation of (1), the composition of the isomorphisms
`π(u_i ∘ pr₀) = pr₀^* π(u_i) ≅ pr₀^* f_i^* x ≅ pr₁^* f_j^* x ≅ pr₁^* π(u_j) = π(u_j ∘ pr₁)`
is of the form `π(r_ij)` for morphisms `r_ij : T_i ×_T T_j ⟶ R`. -/

/- Lemma 78.24.1 (3). In the situation of (1) and (2), the system `(u_i, r_ij)` forms a
`[U/R]`-descent datum. -/

/- Lemma 78.24.1 (4). Any `[U/R]`-descent datum `(u_i, r_ij)` relative to an fppf covering
of `T` arises from an object of `[U/R]_T` as in (1)–(3). -/

/- Lemma 78.24.1 (5). If `x` corresponds to `(u_i, r_ij)` and `y` corresponds to
`(u'_i, r'_ij)` relative to an fppf covering `{f_i : T_i ⟶ T}`, there is a canonical
bijection `Mor_{[U/R]_T}(x, y) ↔` morphisms of `[U/R]`-descent data
`(u_i, r_ij) ⟶ (u'_i, r'_ij)`. -/

/- Lemma 78.24.1 (6). The correspondence of (1)–(5) is compatible with refinements of fppf
coverings: if `x` corresponds to `D` on an fppf covering `family`, then `x` corresponds to the
pullback of `D` along a refinement to another fppf covering `family'`, and agreement of descent
morphisms with fibre morphisms is stable in both directions under the same pullback. -/

