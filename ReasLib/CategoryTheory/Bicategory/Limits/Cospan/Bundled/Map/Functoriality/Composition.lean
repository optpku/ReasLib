/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Coherence
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Functoriality.Composition.Basic

/-!
# Computations for composition functoriality on bundled cospans

The naturality comparison of `Cospan.mapComposition` computes at each cospan vertex to the
standard unitor comparison on the successively mapped vertex morphism. These formulas hide
the induced-bicategory wrapper and make the comparison directly usable by componentwise
proofs.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u w' v' u' w'' v'' u''

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']
variable {B'' : Type u''} [Bicategory.{w'', v''} B'']
variable {S T : Cospan B}

end CategoryTheory.Bicategory.Cospan
