/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.FiniteGaloisFiber
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Galois.Topology

/-!
# Finite étale fibers over a field and Galois theory

This module re-exports finite étale fibers over a field evaluated at a
separable closure, including the comparison with the relative separable
closure inside a chosen algebraic closure. It also makes available
conjugation of automorphisms and the topology on automorphism groups of
Galois-category fiber functors.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped FintypeCatDiscrete

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

end
