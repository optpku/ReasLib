/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Factorization
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback.DimensionLocus

/-!
# Gysin factorizations and flat pullback

This module brings together the Gysin factorization interface and flat
pullback on relative dimension loci. The imports include regular immersions,
smooth relative dimension loci, and the corresponding loci for local complete
intersection morphisms.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle Gysin

end AlgebraicGeometry.BivariantClass
