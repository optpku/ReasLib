/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ChosenPresentation
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Chosen presentations of the étale site and cover lifting

This module re-exports the big and small étale sites associated to a chosen
presentation, including the representation of standard étale and Zariski covers
in the chosen big site. It also exposes the categorical cover-lifting
framework for comparing sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace AlgebraicGeometry.ChosenBigEtaleSite

end AlgebraicGeometry.ChosenBigEtaleSite
