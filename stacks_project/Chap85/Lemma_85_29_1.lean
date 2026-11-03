/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Nerve
import StacksCheckRecall

/-!
# Lemma 85.29.1

A groupoid scheme over `S` determines a 2-coskeletal simplicial scheme over `S`, with the
stated low-degree identities and with degree `n` the n-fold fibre product of `R` over `(s, t)`.

The printed second degree-one degeneracy `(1, e ∘ t)` does not satisfy the pullback condition.
The identity-at-source lift `(1, e ∘ s)` is the necessary correction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

variable {S : Scheme.{u}} (G : GroupoidScheme S)

/- Lemma 85.29.1 (1): a groupoid scheme over `S` determines a 2-coskeletal simplicial scheme `X`. -/

/- Lemma 85.29.1 (2): `X _⦋0⦌` is the object scheme `U`. -/

/- Lemma 85.29.1 (3): `X _⦋1⦌` is the arrow scheme `R`. -/

/- Lemma 85.29.1 (4): `X _⦋2⦌` is the fibre product `R ×_{s,U,t} R`. -/

/- Lemma 85.29.1 (5): the degeneracy `s_0^0` is the identity-arrow map `e`. -/

/- Lemma 85.29.1 (6): the face `d^1_0` is the source map `s`. -/

/- Lemma 85.29.1 (7): the face `d^1_1` is the target map `t`. -/

/- Lemma 85.29.1 (8): the degeneracy `s_0^1` is `(e ∘ t, 1)`. -/

/- Lemma 85.29.1 (9): the degeneracy `s_1^1` is `(1, e ∘ s)`, the identity-at-source lift. -/

/- Lemma 85.29.1 (10): the face `d^2_0` is the earlier-arrow projection `pr_1`. -/

/- Lemma 85.29.1 (11): the face `d^2_1` is the composition map `c`. -/

/- Lemma 85.29.1 (12): the face `d^2_2` is the later-arrow projection `pr_0`. -/

/- Lemma 85.29.1 (13): `X = cosk₂ sk₂ X`. -/

/- Lemma 85.29.1 (14): the n-fold fibre product of `R` over `(s, t)`. -/
@[stacks 07TN]
#check (AlgebraicGeometry.GroupoidScheme.composable G : ℕ → Over S)

/- Lemma 85.29.1 (15): the comparison identifying `X_n` with the n-fold fibre product is an
isomorphism. -/

/- Lemma 85.29.1 (16): adjacent later-first projections are composable over `(s, t)`. -/

/- Lemma 85.29.1 (17): an interior face copies factors before the composed slot. -/

/- Lemma 85.29.1 (18): an interior face composes the two adjacent factors. -/

/- Lemma 85.29.1 (19): an interior face copies factors after the composed slot. -/

/- Lemma 85.29.1 (20): the zeroth face drops the later-most factor. -/

/- Lemma 85.29.1 (21): the last face drops the earlier-most factor. -/

/- Lemma 85.29.1 (22): face operators on the n-fold fibre product match `X.δ`. -/

