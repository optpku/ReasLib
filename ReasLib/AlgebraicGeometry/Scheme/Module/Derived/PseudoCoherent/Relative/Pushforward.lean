/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.ChangeOfBase
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.ClosedEmbedding
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative pseudo-coherence and finite pushforward

This module collects change of base for relative pseudo-coherence over rings, derived
pushforward along closed embeddings, and the scheme theory of finite and affine
morphisms. It reexports the comparison between derived categories of quasi-coherent
modules and ambient complexes with quasi-coherent cohomology, including compatibility
with pushforward.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.IsMPseudoCoherentOver

end AlgebraicGeometry.Scheme.ModuleDerived.IsMPseudoCoherentOver
