/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Coherence
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Functoriality.Identity.Basic

/-!
# Computations for identity functoriality on bundled cospans

The naturality comparison `Cospan.mapIdentity.naturalityIso` computes at each cospan vertex to the
standard naturality comparison of an identity strong transformation. These formulas hide the
induced-bicategory wrapper and make the comparison directly usable by componentwise proofs.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {S T : Cospan B}

end CategoryTheory.Bicategory.Cospan
