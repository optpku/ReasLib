/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Field

/-!
# Étale algebraic spaces over a field

An algebraic space étale over the spectrum of a field is a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 66.16.8: if `S` is a scheme, `k` is a field, and `X ⟶ Spec (CommRingCat.of k)` is an
étale morphism of algebraic spaces over `S`, then `X` is a scheme. This fails for étale morphisms
towards a general scheme. -/

