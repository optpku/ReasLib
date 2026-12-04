/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.JacobsonSpace
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal

/-!
# Jacobson spaces and étale covers

This module re-exports the theory of Jacobson spaces, where closed points are
dense in every closed subspace, together with the big and small étale sites.
It also exposes the locality criterion for an object property that holds exactly
when it holds on every member of a cover.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.JacobsonSpace

end AlgebraicGeometry.Scheme.JacobsonSpace
