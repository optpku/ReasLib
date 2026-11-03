/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Factorization
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
open AlgebraicGeometry.BivariantClass.Gysin

universe u

/- Lemma 42.59.3: the Gysin class of a local complete intersection morphism is independent
of its immersion–smooth factorization, including varying normal ranks and smooth dimensions. -/

