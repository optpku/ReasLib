/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Finite
import StacksCheckRecall

universe w v u

namespace CategoryTheory

open Limits
open SemiRepresentableFamily
open scoped CategoryTheory.SemiRepresentableFamily

open SemiRepresentableFamily.OverFamily

/- Lemma 25.12.6 (094K): a site with pullbacks and enough finite `B`-valued covering families
admits a hypercovering lying degreewise in `B` with finite degree indices, provided these covers
remain covering after adjoining one arrow from an object of `B`. -/

/- Degreewise finiteness is consumed at an arbitrary degree; zero, one, and successor degrees
are lightweight specializations rather than separate existence statements. -/

/- The finite-family owner exposes the single-arrow closure step independently. -/

end CategoryTheory
