/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope

/-!
# Envelopes of schemes

This module reexports `IsEnvelope`. An envelope is a proper, completely
decomposed morphism, so each target point has a point above it with an
isomorphic residue field via the induced map.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsEnvelope

end AlgebraicGeometry.IsEnvelope
