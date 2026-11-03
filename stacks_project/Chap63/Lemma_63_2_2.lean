/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsSupportedInOpen
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale

universe u

/- Lemma 63.2.2: For an abelian étale sheaf and a locally closed subscheme,
two containing Zariski opens on which the subscheme is closed have canonically
equivalent supported sections. For nested opens, this comparison is restriction. -/

