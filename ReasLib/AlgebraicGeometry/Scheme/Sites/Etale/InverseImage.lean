/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Inverse image on the small étale site

This module re-exports base change on small étale sites and the adjunction
that identifies inverse image of sheaves as the left adjoint to direct image
under the sheafification and Kan extension hypotheses. It also exports the
general adjunctions between precomposition and left and right Kan extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
