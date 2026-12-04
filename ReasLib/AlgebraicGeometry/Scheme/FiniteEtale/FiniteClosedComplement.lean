/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PuncturedStrictHenselization
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import Mathlib.CategoryTheory.CatCommSq
public import Mathlib.CategoryTheory.Galois.Action
public import Mathlib.CategoryTheory.Galois.Topology
public import Mathlib.Topology.Constructible

/-!
# Finite étale covers near a finite closed complement

This module gathers the finite étale cover category and material on
punctured spectra and strict henselization for studying covers near omitted
closed points. It also re-exports constructible topology and the Galois
category machinery for actions and the topology on automorphism groups.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.PuncturedSpectrum

universe u v w

namespace AlgebraicGeometry.Scheme.FiniteEtale

end AlgebraicGeometry.Scheme.FiniteEtale
