/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.DualSheafTracePairing
public import Mathlib.Algebra.Module.CharacterModule

/-!
# Trace pairings and character modules on geometric curves

This module re-exports the trace pairing for dual étale sheaves and the
character module of a module. The geometric trace setting uses an open
immersion into a smooth curve over an algebraically closed field and a
positive torsion order invertible in that field.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualGeometricTraceCharacter
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X C : SchemeOverField k) [Curve C] [Smooth C.hom] 
variable  [IsOpenImmersion j]
variable (n : ℕ) (hpos : 0 < n) (hn : IsUnit (n : k))

end ActualGeometricTraceCharacter
