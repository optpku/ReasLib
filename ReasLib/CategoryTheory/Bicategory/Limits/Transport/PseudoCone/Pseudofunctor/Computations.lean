/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Pseudofunctor.Basic

/-!
# Computation API for pseudocone transport

This module exposes the projections of `mapPseudoCone.pseudofunctor` in the forms most useful
to downstream constructions. It keeps clients independent of the internal prelax and coherence
assembly.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uD vD wD uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} {D : Type uD}
variable [Bicategory.{wB, vB} B] [Bicategory.{wD, vD} D]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

-- Data audit: `mapPseudoCone.pseudofunctor.obj.appIso` is definitionally the explicit
-- `mapPseudoCone.appIso`, hence its morphisms are the left unitor and its inverse. Its inherited
-- `sorryAx` dependency comes from Prop-valued pseudofunctor coherence fields appearing in the
-- type of the transported object.

end Pseudofunctor

end CategoryTheory
