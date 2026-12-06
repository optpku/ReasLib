/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Polynomial.RootFactorization
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-!
# The two factorizations

A polynomial `p` of degree `n` over `ℂ` splits, so it factors over its roots, and so does `p'`.
For monic `p`, the blog post writes these as

  `p(z) = (z-a) ∏ⱼ (z - zⱼ)`,   `p'(z) = n ∏ⱼ (z - a + 1/qⱼ)`,

where `a` is the distinguished root, the `zⱼ` are the others, and the critical points are
written as `a - 1/qⱼ` — possible exactly because each lies at distance at least `1` from `a`,
which puts each `qⱼ` in the closed unit disk.

The first factorization assumes that `a` is a root of `p`. The second uses an arbitrary
complex center `a` whose distance from every critical point is at least `1`. Both apply
at `|a| = 1`, as needed for the boundary case of Rubinstein's theorem, and neither
requires `a` to be real or nonzero.

Roots are kept as **multisets** throughout, which is how Mathlib produces them and what allows
repeated roots without comment.

A note on the proofs: the root multisets are extracted with `obtain ⟨z, hz⟩ : ∃ z, … := ⟨_, rfl⟩`
rather than named with `set`.  Rewriting `p = C p.leadingCoeff * (p.roots.map …).prod` into a
goal that still mentions `p.roots` otherwise loops, and `set` leaves a local definition that
rewriting unfolds again.  An opaque local is what is wanted.

## Main statements

* `Sendov.Classical.exists_root_multiset`: the factorization of `p` over `a` and the other roots;
* `Sendov.Classical.exists_crit_multiset`: the factorization of `p'` over the reciprocal coordinates `q`.
-/

public section

namespace Sendov.Classical

open Polynomial

/- sendov | Sendov.Classical.Counterexample | HigherDerivativeSendov_2026.Sendov.Classical.Counterexample.Factor -/
#check (_root_.Polynomial.exists_unitDisk_root_factorization :
  ∀ {n : ℕ} (_ : 1 ≤ n) {p : ℂ[X]} (_ : p.natDegree = n)
    (_ : ∀ w ∈ p.roots, ‖w‖ ≤ 1) {a : ℂ} (_ : p.eval a = 0),
    ∃ z : Multiset ℂ, z.card = n - 1 ∧ (∀ w ∈ z, ‖w‖ ≤ 1) ∧
      p = C p.leadingCoeff * ((X - C a) * (z.map (fun w => X - C w)).prod))

#check (_root_.Polynomial.exists_reciprocal_derivative_factorization :
  ∀ {n : ℕ} (_ : 2 ≤ n) {p : ℂ[X]} (_ : p.natDegree = n) {a : ℂ}
    (_ : ∀ w : ℂ, (derivative p).eval w = 0 → 1 ≤ ‖w - a‖),
    ∃ q : Multiset ℂ, q.card = n - 1 ∧ (∀ v ∈ q, ‖v‖ ≤ 1) ∧ (∀ v ∈ q, v ≠ 0) ∧
      derivative p = C ((n : ℂ) * p.leadingCoeff)
        * (q.map (fun v => X - C (a - v⁻¹))).prod)

/-- The factorization of `p` over its roots, with the distinguished root `a` split off. -/
theorem exists_root_multiset {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hdeg : p.natDegree = n)
    (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1) {a : ℂ} (hpa : p.eval a = 0) :
    ∃ z : Multiset ℂ, z.card = n - 1 ∧ (∀ w ∈ z, ‖w‖ ≤ 1) ∧
      p = C p.leadingCoeff * ((X - C a) * (z.map (fun w => X - C w)).prod) :=
  Polynomial.exists_unitDisk_root_factorization hn hdeg hroots hpa

/-- The factorization of `p'`.  Each critical point `w` lies at distance at least `1` from `a`,
so `(a - w)⁻¹` lies in the closed unit disk and `w = a - ((a-w)⁻¹)⁻¹`. -/
theorem exists_crit_multiset {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hdeg : p.natDegree = n) {a : ℂ}
    (hcrit : ∀ w : ℂ, (derivative p).eval w = 0 → 1 ≤ ‖w - a‖) :
    ∃ q : Multiset ℂ, q.card = n - 1 ∧ (∀ v ∈ q, ‖v‖ ≤ 1) ∧ (∀ v ∈ q, v ≠ 0) ∧
      derivative p = C ((n : ℂ) * p.leadingCoeff)
        * (q.map (fun v => X - C (a - v⁻¹))).prod :=
  Polynomial.exists_reciprocal_derivative_factorization hn hdeg hcrit

end Sendov.Classical
