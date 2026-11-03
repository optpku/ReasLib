/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Polarized.RimSchlessinger
public import ReasLib.AlgebraicGeometry.Polarized.Tangent
import StacksCheckRecall

/-!
# Finite-dimensional tangent and infinitesimal automorphism spaces of Polarized

For a polarized proper scheme over a field, the Artin deformation spaces at
finite-type field points and the geometric deformation spaces over arbitrary
fields are finite dimensional.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidsOver
open AlgebraicGeometry.GroupoidsOver.Predeformation
open AlgebraicGeometry.Polarized

universe u

/- Lemma 99.14.10: The Artin tangent and infinitesimal automorphism spaces of a
polarized proper scheme at a finite-type field point, and its geometric tangent
and infinitesimal automorphism spaces over an arbitrary field, are finite dimensional. -/

