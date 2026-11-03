/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ToTerminal
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

section Affine

variable (X : Scheme.{u}) [IsAffine X]

/- Remark 26.21.18 (1): affine schemes have the absolute compactness and separation properties
used in the remark. -/
@[stacks 0816] #check (inferInstance : CompactSpace X)
@[stacks 0816] #check (inferInstance : QuasiSeparatedSpace X)
@[stacks 0816] #check (inferInstance : X.IsSeparated)

end Affine

/- Remark 26.21.18: quasi-compact, quasi-separated, and separated absolute properties are the
terminal-object forms of the corresponding morphism properties. -/

/- Remark 26.21.18 (2) and (3): the terminal-morphism criterion and pullback theorem specialize
to each of the four properties used in the source. -/
section QuasiSeparated

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)
variable (hX : MorphismProperty.toTerminal @QuasiSeparated X)
variable (hY : MorphismProperty.toTerminal @QuasiSeparated Y)
variable (hZ : MorphismProperty.toTerminal @QuasiSeparated Z)

end QuasiSeparated

section Separated

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)
variable (hX : MorphismProperty.toTerminal @IsSeparated X)
variable (hY : MorphismProperty.toTerminal @IsSeparated Y)
variable (hZ : MorphismProperty.toTerminal @IsSeparated Z)

end Separated

section QuasiCompactQuasiSeparated

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)
variable (hX : MorphismProperty.toTerminal (@QuasiCompact ⊓ @QuasiSeparated) X)
variable (hY : MorphismProperty.toTerminal (@QuasiCompact ⊓ @QuasiSeparated) Y)
variable (hZ : MorphismProperty.toTerminal (@QuasiCompact ⊓ @QuasiSeparated) Z)

end QuasiCompactQuasiSeparated

section QuasiCompactSeparated

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)
variable (hX : MorphismProperty.toTerminal (@QuasiCompact ⊓ @IsSeparated) X)
variable (hY : MorphismProperty.toTerminal (@QuasiCompact ⊓ @IsSeparated) Y)
variable (hZ : MorphismProperty.toTerminal (@QuasiCompact ⊓ @IsSeparated) Z)

end QuasiCompactSeparated
