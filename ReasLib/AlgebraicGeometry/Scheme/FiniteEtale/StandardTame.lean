/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.UniformizerRoot

/-!
# Finite étale covers and uniformizer roots

This module brings together finite étale covers and the finite locally free
construction obtained by adjoining a root of a uniformizer. The latter
provides the standard local model for tame ramification when the root degree
is invertible in the residue field.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

end AlgebraicGeometry.Scheme.FiniteEtale
