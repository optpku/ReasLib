/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Factorization
public import ReasLib.AlgebraicGeometry.BivariantClass.Commutation

/-!
# Imports for Gysin commutation

This module re-exports the Gysin factorization and bivariant commutation modules.
They bring together regular immersions, smooth relative dimension loci, local
complete intersections, and the imports for composing bivariant classes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom.VirtualNormalBundle Gysin

end AlgebraicGeometry.BivariantClass
