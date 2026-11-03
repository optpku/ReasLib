/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Fpqc
import StacksCheckRecall

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme.DescentData.Pullback

variable {S : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S}
variable {𝒱 : SemiRepresentableFamily.Over.{w} S}

/- Lemma 35.35.11 (1): pullback of scheme descent data along a refinement between fpqc
covering families is fully faithful. -/

end AlgebraicGeometry.Scheme.DescentData.Pullback

namespace AlgebraicGeometry.Scheme.DescentData

variable {S : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S}

/- Lemma 35.35.11 (2): restriction from schemes over `S` to descent data for any fpqc
covering family of `S` is fully faithful. -/

end AlgebraicGeometry.Scheme.DescentData
