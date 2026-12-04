/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Normalized.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.NormalizedSequence
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic

/-!
# Imports for geometric properties of normalized blowup sequences

This module collects the imports for normalized blowups and their sequences
alongside Krull dimension, projective space over an affine base, and Nagata
schemes. It also re-exports the predicate for modifications, which are proper
birational morphisms between integral schemes.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.NormalizedBlowupSequence

end AlgebraicGeometry.Scheme.NormalizedBlowupSequence
