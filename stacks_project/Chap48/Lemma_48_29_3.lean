/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.FundamentalClass
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped AlgebraicGeometry

universe u

/- Lemma 48.29.3: if `Y` is Cohen–Macaulay, `f` admits an immersion followed by a
proper smooth factorization, is Koszul at points of local dimension at most one,
and has generic residue-field transcendence degree `r`, then the fundamental-class
map from `Λ[r] Ω` to the degree `−r` upper-shriek cohomology sheaf is an isomorphism
on smooth stalks. -/

