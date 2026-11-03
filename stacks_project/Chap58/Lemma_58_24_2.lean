/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.FiniteEtalePurity
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.PuncturedSpectrum
open IsLocalRing

universe u

/- Lemma 58.24.2: let `A` be a Noetherian local ring and `f` an element of its
maximal ideal. If `A` is `f`-adically complete, `f` is a
nonzerodivisor, `H¹_m(A ⧸ fA)` and `H²_m(A ⧸ fA)` are finite `A`-modules, and
purity holds at `(A_f)_p` for every maximal ideal `p` of `A_f`, then the restriction
functor `FÉt_U ⟶ FÉt_{U₀}` identified with
`Scheme.finiteEtaleBaseChange (principalQuotientMap f)` is essentially
surjective. -/

