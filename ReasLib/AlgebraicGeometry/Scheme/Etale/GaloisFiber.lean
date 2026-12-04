/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Action.Continuous
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Étale fibre functors and profinite Galois groups

This module reexports the construction of points of the small étale site from morphisms
out of spectra of separably closed fields, together with the associated fibre functors.
It also reexports continuous group actions and the description of the Galois group of
a Galois extension as an inverse limit of the Galois groups of its finite Galois
subextensions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

end
