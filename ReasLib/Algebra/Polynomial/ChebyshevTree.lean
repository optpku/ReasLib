/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Tree.Lookup
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees0To15
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees32To47
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees48To63
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees64To79
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees80To95
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevCoefficients
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees112To127
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees128To143
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees144To159
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows160To175
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees176To191
public import ReasLib.Algebra.Polynomial.ChebyshevCoefficients.FirstKind192To207
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees208To223
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees224To239
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees240To255
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degree256
public import ReasLib.Algebra.Polynomial.IntCoefficients
public import ReasLib.Algebra.Polynomial.ChebyshevCache
import Mathlib.Data.Fintype.Fin

/-!
# First-kind Chebyshev lookup through degree 256

`ADMM.UnitCircle.LowerCertificate.Data.chebyshevTree` stores integer coefficient lists
in ascending order of powers, indexed by degree. The cache validity theorem checks
the initial rows `[1]` and `[0, 1]` and assembles the coefficient identities for
`T_(n+2) = 2 * X * T_(n+1) - T_n` through degree 256.

`Polynomial.Chebyshev.tree_eval` shows that Horner evaluation over the reals of
the stored row cast to rational coefficients gives the corresponding first-kind Chebyshev
polynomial at any real argument.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Data

set_option linter.style.longLine false in
/-- A lookup tree indexed by degree from 0 through 256, storing the integer coefficients of
the first-kind Chebyshev polynomials in ascending order of powers. -/
def chebyshevTree : LookupTree (List ℤ) := (.node 128 (.node 64 (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow0) (.leaf chebyshevRow1)) (.node 1 (.leaf chebyshevRow2) (.leaf chebyshevRow3))) (.node 2 (.node 1 (.leaf chebyshevRow4) (.leaf chebyshevRow5)) (.node 1 (.leaf chebyshevRow6) (.leaf chebyshevRow7)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow8) (.leaf chebyshevRow9)) (.node 1 (.leaf chebyshevRow10) (.leaf chebyshevRow11))) (.node 2 (.node 1 (.leaf chebyshevRow12) (.leaf chebyshevRow13)) (.node 1 (.leaf chebyshevRow14) (.leaf chebyshevRow15))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow16) (.leaf chebyshevRow17)) (.node 1 (.leaf chebyshevRow18) (.leaf chebyshevRow19))) (.node 2 (.node 1 (.leaf chebyshevRow20) (.leaf chebyshevRow21)) (.node 1 (.leaf chebyshevRow22) (.leaf chebyshevRow23)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow24) (.leaf chebyshevRow25)) (.node 1 (.leaf chebyshevRow26) (.leaf chebyshevRow27))) (.node 2 (.node 1 (.leaf chebyshevRow28) (.leaf chebyshevRow29)) (.node 1 (.leaf chebyshevRow30) (.leaf chebyshevRow31)))))) (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow32) (.leaf chebyshevRow33)) (.node 1 (.leaf chebyshevRow34) (.leaf chebyshevRow35))) (.node 2 (.node 1 (.leaf chebyshevRow36) (.leaf chebyshevRow37)) (.node 1 (.leaf chebyshevRow38) (.leaf chebyshevRow39)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow40) (.leaf chebyshevRow41)) (.node 1 (.leaf chebyshevRow42) (.leaf chebyshevRow43))) (.node 2 (.node 1 (.leaf chebyshevRow44) (.leaf chebyshevRow45)) (.node 1 (.leaf chebyshevRow46) (.leaf chebyshevRow47))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow48) (.leaf chebyshevRow49)) (.node 1 (.leaf chebyshevRow50) (.leaf chebyshevRow51))) (.node 2 (.node 1 (.leaf chebyshevRow52) (.leaf chebyshevRow53)) (.node 1 (.leaf chebyshevRow54) (.leaf chebyshevRow55)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow56) (.leaf chebyshevRow57)) (.node 1 (.leaf chebyshevRow58) (.leaf chebyshevRow59))) (.node 2 (.node 1 (.leaf chebyshevRow60) (.leaf chebyshevRow61)) (.node 1 (.leaf chebyshevRow62) (.leaf chebyshevRow63))))))) (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow64) (.leaf chebyshevRow65)) (.node 1 (.leaf chebyshevRow66) (.leaf chebyshevRow67))) (.node 2 (.node 1 (.leaf chebyshevRow68) (.leaf chebyshevRow69)) (.node 1 (.leaf chebyshevRow70) (.leaf chebyshevRow71)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow72) (.leaf chebyshevRow73)) (.node 1 (.leaf chebyshevRow74) (.leaf chebyshevRow75))) (.node 2 (.node 1 (.leaf chebyshevRow76) (.leaf chebyshevRow77)) (.node 1 (.leaf chebyshevRow78) (.leaf chebyshevRow79))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow80) (.leaf chebyshevRow81)) (.node 1 (.leaf chebyshevRow82) (.leaf chebyshevRow83))) (.node 2 (.node 1 (.leaf chebyshevRow84) (.leaf chebyshevRow85)) (.node 1 (.leaf chebyshevRow86) (.leaf chebyshevRow87)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow88) (.leaf chebyshevRow89)) (.node 1 (.leaf chebyshevRow90) (.leaf chebyshevRow91))) (.node 2 (.node 1 (.leaf chebyshevRow92) (.leaf chebyshevRow93)) (.node 1 (.leaf chebyshevRow94) (.leaf chebyshevRow95)))))) (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow96) (.leaf chebyshevRow97)) (.node 1 (.leaf chebyshevRow98) (.leaf chebyshevRow99))) (.node 2 (.node 1 (.leaf chebyshevRow100) (.leaf chebyshevRow101)) (.node 1 (.leaf chebyshevRow102) (.leaf chebyshevRow103)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow104) (.leaf chebyshevRow105)) (.node 1 (.leaf chebyshevRow106) (.leaf chebyshevRow107))) (.node 2 (.node 1 (.leaf chebyshevRow108) (.leaf chebyshevRow109)) (.node 1 (.leaf chebyshevRow110) (.leaf chebyshevRow111))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow112) (.leaf chebyshevRow113)) (.node 1 (.leaf chebyshevRow114) (.leaf chebyshevRow115))) (.node 2 (.node 1 (.leaf chebyshevRow116) (.leaf chebyshevRow117)) (.node 1 (.leaf chebyshevRow118) (.leaf chebyshevRow119)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow120) (.leaf chebyshevRow121)) (.node 1 (.leaf chebyshevRow122) (.leaf chebyshevRow123))) (.node 2 (.node 1 (.leaf chebyshevRow124) (.leaf chebyshevRow125)) (.node 1 (.leaf chebyshevRow126) (.leaf chebyshevRow127)))))))) (.node 64 (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow128) (.leaf chebyshevRow129)) (.node 1 (.leaf chebyshevRow130) (.leaf chebyshevRow131))) (.node 2 (.node 1 (.leaf chebyshevRow132) (.leaf chebyshevRow133)) (.node 1 (.leaf chebyshevRow134) (.leaf chebyshevRow135)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow136) (.leaf chebyshevRow137)) (.node 1 (.leaf chebyshevRow138) (.leaf chebyshevRow139))) (.node 2 (.node 1 (.leaf chebyshevRow140) (.leaf chebyshevRow141)) (.node 1 (.leaf chebyshevRow142) (.leaf chebyshevRow143))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow144) (.leaf chebyshevRow145)) (.node 1 (.leaf chebyshevRow146) (.leaf chebyshevRow147))) (.node 2 (.node 1 (.leaf chebyshevRow148) (.leaf chebyshevRow149)) (.node 1 (.leaf chebyshevRow150) (.leaf chebyshevRow151)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow152) (.leaf chebyshevRow153)) (.node 1 (.leaf chebyshevRow154) (.leaf chebyshevRow155))) (.node 2 (.node 1 (.leaf chebyshevRow156) (.leaf chebyshevRow157)) (.node 1 (.leaf chebyshevRow158) (.leaf chebyshevRow159)))))) (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow160) (.leaf chebyshevRow161)) (.node 1 (.leaf chebyshevRow162) (.leaf chebyshevRow163))) (.node 2 (.node 1 (.leaf chebyshevRow164) (.leaf chebyshevRow165)) (.node 1 (.leaf chebyshevRow166) (.leaf chebyshevRow167)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow168) (.leaf chebyshevRow169)) (.node 1 (.leaf chebyshevRow170) (.leaf chebyshevRow171))) (.node 2 (.node 1 (.leaf chebyshevRow172) (.leaf chebyshevRow173)) (.node 1 (.leaf chebyshevRow174) (.leaf chebyshevRow175))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow176) (.leaf chebyshevRow177)) (.node 1 (.leaf chebyshevRow178) (.leaf chebyshevRow179))) (.node 2 (.node 1 (.leaf chebyshevRow180) (.leaf chebyshevRow181)) (.node 1 (.leaf chebyshevRow182) (.leaf chebyshevRow183)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow184) (.leaf chebyshevRow185)) (.node 1 (.leaf chebyshevRow186) (.leaf chebyshevRow187))) (.node 2 (.node 1 (.leaf chebyshevRow188) (.leaf chebyshevRow189)) (.node 1 (.leaf chebyshevRow190) (.leaf chebyshevRow191))))))) (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow192) (.leaf chebyshevRow193)) (.node 1 (.leaf chebyshevRow194) (.leaf chebyshevRow195))) (.node 2 (.node 1 (.leaf chebyshevRow196) (.leaf chebyshevRow197)) (.node 1 (.leaf chebyshevRow198) (.leaf chebyshevRow199)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow200) (.leaf chebyshevRow201)) (.node 1 (.leaf chebyshevRow202) (.leaf chebyshevRow203))) (.node 2 (.node 1 (.leaf chebyshevRow204) (.leaf chebyshevRow205)) (.node 1 (.leaf chebyshevRow206) (.leaf chebyshevRow207))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow208) (.leaf chebyshevRow209)) (.node 1 (.leaf chebyshevRow210) (.leaf chebyshevRow211))) (.node 2 (.node 1 (.leaf chebyshevRow212) (.leaf chebyshevRow213)) (.node 1 (.leaf chebyshevRow214) (.leaf chebyshevRow215)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow216) (.leaf chebyshevRow217)) (.node 1 (.leaf chebyshevRow218) (.leaf chebyshevRow219))) (.node 2 (.node 1 (.leaf chebyshevRow220) (.leaf chebyshevRow221)) (.node 1 (.leaf chebyshevRow222) (.leaf chebyshevRow223)))))) (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow224) (.leaf chebyshevRow225)) (.node 1 (.leaf chebyshevRow226) (.leaf chebyshevRow227))) (.node 2 (.node 1 (.leaf chebyshevRow228) (.leaf chebyshevRow229)) (.node 1 (.leaf chebyshevRow230) (.leaf chebyshevRow231)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow232) (.leaf chebyshevRow233)) (.node 1 (.leaf chebyshevRow234) (.leaf chebyshevRow235))) (.node 2 (.node 1 (.leaf chebyshevRow236) (.leaf chebyshevRow237)) (.node 1 (.leaf chebyshevRow238) (.leaf chebyshevRow239))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow240) (.leaf chebyshevRow241)) (.node 1 (.leaf chebyshevRow242) (.leaf chebyshevRow243))) (.node 2 (.node 1 (.leaf chebyshevRow244) (.leaf chebyshevRow245)) (.node 1 (.leaf chebyshevRow246) (.leaf chebyshevRow247)))) (.node 4 (.node 2 (.node 1 (.leaf chebyshevRow248) (.leaf chebyshevRow249)) (.node 1 (.leaf chebyshevRow250) (.leaf chebyshevRow251))) (.node 2 (.node 1 (.leaf chebyshevRow252) (.leaf chebyshevRow253)) (.node 1 (.leaf chebyshevRow254) (.node 1 (.leaf chebyshevRow255) (.leaf chebyshevRow256))))))))))

end ADMM.UnitCircle.LowerCertificate.Data

namespace Polynomial.Chebyshev

open ADMM.UnitCircle.LowerCertificate.Data (chebyshevTree)

set_option maxRecDepth 8192 in
/-- For starting degrees 0 through 15, the row two degrees later is the zero-padded sum
of twice the next row shifted by one power and the negation of the starting row. -/
theorem tree_recurrence_zero_to_fifteen : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 16 through 31, the first-kind Chebyshev coefficient list two
degrees later is the zero-padded sum of twice the next list shifted by one power and
the negation of the starting list. -/
theorem tree_recurrence_sixteen_to_thirty_one : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 16 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 16 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 16))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 32 through 47, the stored ascending coefficient list of the
first-kind Chebyshev polynomial two degrees later is the zero-padded sum of twice
the next list shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_thirty_two_to_forty_seven : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 32 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 32 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 32))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 48 through 63, the stored ascending coefficient list of the
first-kind Chebyshev polynomial two degrees later is the zero-padded sum of twice
the next list shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_forty_eight_to_sixty_three : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 48 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 48 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 48))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 64 through 79, the stored ascending coefficient list of the
first-kind Chebyshev polynomial two degrees later is the zero-padded sum of twice
the next list shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_sixty_four_to_seventy_nine : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 64 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 64 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 64))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 80 through 95, the stored ascending coefficient list of the
first-kind Chebyshev polynomial two degrees later is the zero-padded sum of twice
the next list shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_eighty_to_ninety_five : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 80 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 80 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 80))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 96 through 111, the stored ascending coefficient list of the
first-kind Chebyshev polynomial two degrees later is the zero-padded sum of twice
the next list shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_ninety_six_to_one_hundred_eleven : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 96 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 96 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 96))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 112 through 127, the stored ascending coefficient list of the
first-kind Chebyshev polynomial two degrees later is the zero-padded sum of twice
the next list shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_one_hundred_twelve_to_one_hundred_twenty_seven : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 112 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 112 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 112))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 128 through 143, the stored ascending coefficient list of the
first-kind Chebyshev polynomial two degrees later is the zero-padded sum of twice
the next list shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_one_hundred_twenty_eight_to_one_hundred_forty_three : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 128 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 128 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 128))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 144 through 159, the stored ascending coefficient list of the
first-kind Chebyshev polynomial two degrees later is the zero-padded sum of twice
the next list shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_one_hundred_forty_four_to_one_hundred_fifty_nine : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 144 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 144 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 144))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 160 through 175, the stored integer coefficient list of the
first-kind Chebyshev polynomial two degrees later, in ascending order of powers, is the
zero-padded sum of twice the next list shifted by one power and the negation of the
starting list. -/
theorem tree_recurrence_one_hundred_sixty_to_one_hundred_seventy_five : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 160 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 160 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 160))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 176 through 191, the stored coefficient list of the first-kind
Chebyshev polynomial two degrees later is the zero-padded sum of twice the next list
shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_one_hundred_seventy_six_to_one_hundred_ninety_one : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 176 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 176 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 176))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 192 through 207, the stored coefficient list of the first-kind
Chebyshev polynomial two degrees later is the zero-padded sum of twice the next list
shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_one_hundred_ninety_two_to_two_hundred_seven : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 192 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 192 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 192))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 208 through 223, the stored coefficient list two degrees later is
obtained by shifting twice the next list by one power and adding the negated starting list. -/
theorem tree_recurrence_two_hundred_eight_to_two_hundred_twenty_three : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 208 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 208 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 208))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 224 through 239, the stored coefficient list two degrees later is
obtained by shifting twice the next list by one power and adding the negated starting list. -/
theorem tree_recurrence_two_hundred_twenty_four_to_two_hundred_thirty_nine : ∀ i : Fin 16,
    chebyshevTree.get (i.val + 224 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 224 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 224))) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For starting degrees 240 through 254, the stored ascending integer coefficient list
of the first-kind Chebyshev polynomial two degrees later is the zero-padded sum of twice
the next list shifted by one power and the negation of the starting list. -/
theorem tree_recurrence_two_hundred_forty_to_two_hundred_fifty_four : ∀ i : Fin 15,
    chebyshevTree.get (i.val + 240 + 2) = Polynomial.Int.add
      (0 :: Polynomial.Int.scale 2 (chebyshevTree.get (i.val + 240 + 1)))
      (Polynomial.Int.scale (-1) (chebyshevTree.get (i.val + 240))) := by
  decide +kernel

/-- The stored first-kind Chebyshev coefficient lists have seeds `[1]` and `[0, 1]`
and satisfy the zero-padded coefficient recurrence through degree 256. -/
theorem tree_cache_valid :
    ADMM.UnitCircle.LowerCertificate.ChebyshevCacheValid chebyshevTree.get 256 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro i
  by_cases h0 : i.val < 16
  · exact tree_recurrence_zero_to_fifteen ⟨i.val, h0⟩
  · by_cases h1 : i.val < 32
    · have he := tree_recurrence_sixteen_to_thirty_one ⟨i.val - 16, by omega⟩
      simpa only [Nat.sub_add_cancel (show 16 ≤ i.val by omega)] using he
    · by_cases h2 : i.val < 48
      · have he := tree_recurrence_thirty_two_to_forty_seven ⟨i.val - 32, by omega⟩
        simpa only [Nat.sub_add_cancel (show 32 ≤ i.val by omega)] using he
      · by_cases h3 : i.val < 64
        · have he := tree_recurrence_forty_eight_to_sixty_three ⟨i.val - 48, by omega⟩
          simpa only [Nat.sub_add_cancel (show 48 ≤ i.val by omega)] using he
        · by_cases h4 : i.val < 80
          · have he := tree_recurrence_sixty_four_to_seventy_nine
              ⟨i.val - 64, by omega⟩
            simpa only [Nat.sub_add_cancel (show 64 ≤ i.val by omega)] using he
          · by_cases h5 : i.val < 96
            · have he := tree_recurrence_eighty_to_ninety_five
                ⟨i.val - 80, by omega⟩
              simpa only [Nat.sub_add_cancel (show 80 ≤ i.val by omega)] using he
            · by_cases h6 : i.val < 112
              · have he := tree_recurrence_ninety_six_to_one_hundred_eleven
                  ⟨i.val - 96, by omega⟩
                simpa only [Nat.sub_add_cancel (show 96 ≤ i.val by omega)] using he
              · by_cases h7 : i.val < 128
                · have he := tree_recurrence_one_hundred_twelve_to_one_hundred_twenty_seven
                    ⟨i.val - 112, by omega⟩
                  simpa only [Nat.sub_add_cancel (show 112 ≤ i.val by omega)] using he
                · by_cases h8 : i.val < 144
                  · have he := tree_recurrence_one_hundred_twenty_eight_to_one_hundred_forty_three
                      ⟨i.val - 128, by omega⟩
                    simpa only [Nat.sub_add_cancel (show 128 ≤ i.val by omega)] using he
                  · by_cases h9 : i.val < 160
                    · have he := tree_recurrence_one_hundred_forty_four_to_one_hundred_fifty_nine
                        ⟨i.val - 144, by omega⟩
                      simpa only [Nat.sub_add_cancel (show 144 ≤ i.val by omega)] using he
                    · by_cases h10 : i.val < 176
                      · have he := tree_recurrence_one_hundred_sixty_to_one_hundred_seventy_five
                          ⟨i.val - 160, by omega⟩
                        simpa only [Nat.sub_add_cancel (show 160 ≤ i.val by omega)] using he
                      · by_cases h11 : i.val < 192
                        · have he := tree_recurrence_one_hundred_seventy_six_to_one_hundred_ninety_one
                            ⟨i.val - 176, by omega⟩
                          simpa only [Nat.sub_add_cancel (show 176 ≤ i.val by omega)] using he
                        · by_cases h12 : i.val < 208
                          · have he := tree_recurrence_one_hundred_ninety_two_to_two_hundred_seven
                              ⟨i.val - 192, by omega⟩
                            simpa only [Nat.sub_add_cancel (show 192 ≤ i.val by omega)] using he
                          · by_cases h13 : i.val < 224
                            · have he := tree_recurrence_two_hundred_eight_to_two_hundred_twenty_three
                                ⟨i.val - 208, by omega⟩
                              simpa only [Nat.sub_add_cancel (show 208 ≤ i.val by omega)] using he
                            · by_cases h14 : i.val < 240
                              · have he := tree_recurrence_two_hundred_twenty_four_to_two_hundred_thirty_nine
                                  ⟨i.val - 224, by omega⟩
                                simpa only [Nat.sub_add_cancel (show 224 ≤ i.val by omega)] using he
                              ·
                                have he := tree_recurrence_two_hundred_forty_to_two_hundred_fifty_four
                                  ⟨i.val - 240, by omega⟩
                                simpa only [Nat.sub_add_cancel (show 240 ≤ i.val by omega)] using he

/-- For each natural degree `m ≤ 256` and real input `x`, Horner evaluation of the
rational cast of the stored coefficients agrees with the first-kind Chebyshev polynomial. -/
theorem tree_eval {m : ℕ} (hm : m ≤ 256) (x : ℝ) :
    Polynomial.Rat.evaluate (Polynomial.Int.toRational (chebyshevTree.get m)) x =
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x :=
  ADMM.UnitCircle.LowerCertificate.chebyshevCache_sound tree_cache_valid hm x

end Polynomial.Chebyshev
