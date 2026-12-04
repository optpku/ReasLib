/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pushforward
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison

/-!
# Sections and derived functors on the Zariski site

This module brings together the Zariski-site pushforward imports and the general
machinery for derived sections and derived inverse image of abelian sheaves. The
site comparison identifies sections of a pushforward over an object with sections
over its image, and gives a global-sections comparison when the site functor
preserves the terminal object.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v dX dX'

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
