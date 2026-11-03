/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.SimplicialScheme.Module.Pullback
public import stacks_project.Chap85.Lemma_85_2_3
public import stacks_project.Chap85.Lemma_85_28_1_Ringed

/-!
# Ringed morphisms of Zariski sites of simplicial schemes

A morphism of simplicial schemes induces a morphism of Zariski ringed sites, with
underlying site functor `zariskiMap` and structure-sheaf map assembled from the
stagewise maps `toRingCatSheafHom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject Opposite AlgebraicGeometry
open RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.SimplicialObject

end AlgebraicGeometry.SimplicialObject
