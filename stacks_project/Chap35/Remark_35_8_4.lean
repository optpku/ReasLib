/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.RingedTopos
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.RingedTopos
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u uC vC uD vD

section Generic

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/- Remark 35.8.4 (1): every previously established morphism of sites whose realizations are
related by a scheme projection becomes a morphism of ringed sites. -/

/- Remark 35.8.4 (2): the underlying functor of the induced ringed-site morphism is the
given morphism of sites. -/

/- Remark 35.8.4 (3): objectwise, the projection-induced structure map is pullback on global
sections. -/

end Generic

section RingedSites

variable {S T : Scheme.{u}}

/- Remark 35.8.4 (4): every previously established pullback morphism between standard big
scheme sites becomes a morphism of ringed sites. -/

/- Remark 35.8.4 (5): a scheme morphism induces a morphism of small étale ringed sites. -/

/- Remark 35.8.4 (6): a scheme morphism induces a morphism of small Zariski ringed sites. -/

end RingedSites

section EtaleRingedTopos

variable {S T : Scheme.{u}}

/- Remark 35.8.4 (7): small-to-big étale relocalization is canonically a morphism of
ringed topoi. -/

/- Remark 35.8.4 (8): the underlying morphism of topoi identifies the small-to-big étale
ringed topos with the cited relocalization morphism. -/

/- Remark 35.8.4 (9): for the small-to-big étale morphism, inverse image carries the big
structure sheaf isomorphically to the small structure sheaf. -/

end EtaleRingedTopos

section ZariskiRingedTopos

variable {S T : Scheme.{u}}

/- Remark 35.8.4 (10): small-to-big Zariski relocalization is canonically a morphism of
ringed topoi. -/

/- Remark 35.8.4 (11): the underlying morphism of topoi identifies the small-to-big Zariski
ringed topos with the cited relocalization morphism. -/

/- Remark 35.8.4 (12): for the small-to-big Zariski morphism, inverse image carries the big
structure sheaf isomorphically to the small structure sheaf. -/

end ZariskiRingedTopos
