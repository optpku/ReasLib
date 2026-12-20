/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Total

/-!
# Transport for total displayed morphisms

Total morphisms are indexed by their source and target total objects.  This leaf provides the
canonical equality transport for those endpoints and reindexing along equal base arrows.  It
complements the base-arrow and displayed-endpoint transports in `DisplayedCategory.Transport`.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

namespace DisplayedCategory.Total.Hom

variable {D : DisplayedCategory C}

/-- Transport a total morphism along an equality of its base morphism. -/
@[stacks 015N "base-arrow transport for displayed-category total morphisms"]
def reindex {X Y : DisplayedCategory.Total D}
    {f : DisplayedCategory.Total.Hom D X Y} {g : X.base ⟶ Y.base}
    (h : f.base = g) : DisplayedCategory.Total.Hom D X Y where
  base := g
  displayed := DisplayedCategory.Hom.cast D h f.displayed

end DisplayedCategory.Total.Hom

end CategoryTheory
