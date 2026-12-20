/-
Source: https://github.com/openai/math
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import ReasLib.Analysis.Real.RatBall.Exp
public import ReasLib.Computability.Primrec.FunProp

/-!
# Primitive-recursive certified enclosures

The encoding stores the center and the radius as two reduced rationals.
All precision parameters are explicit, including the truncation length
for the exponential.
-/

@[expose] public section
open Encodable
open scoped Rat.ReducedPair

instance RatBall.instPrimcodable : Primcodable RatBall :=
  Primcodable.ofEquiv (ℚ × ℚ) RatBall.equivProd

namespace Primrec

theorem ratBall_center : Primrec RatBall.center :=
  Primrec.fst.comp (Primrec.of_equiv (e := RatBall.equivProd))

theorem ratBall_radius : Primrec RatBall.radius :=
  Primrec.snd.comp (Primrec.of_equiv (e := RatBall.equivProd))

theorem ratBall_mk : Primrec₂ RatBall.mk := by
  apply Primrec.encode_iff.mp
  exact (Primrec.encode : Primrec (@encode (ℚ × ℚ) _))

theorem ratBall_point : Primrec RatBall.point := ratBall_mk.comp .id (.const 0)

theorem ratBall_add : Primrec₂ RatBall.add :=
  ratBall_mk.comp (rat_add.comp (ratBall_center.comp .fst) (ratBall_center.comp .snd))
    (rat_add.comp (ratBall_radius.comp .fst) (ratBall_radius.comp .snd))

theorem ratBall_neg : Primrec RatBall.neg :=
  ratBall_mk.comp (rat_neg.comp ratBall_center) ratBall_radius

theorem ratBall_mul : Primrec₂ RatBall.mul :=
  ratBall_mk.comp (rat_mul.comp (ratBall_center.comp .fst) (ratBall_center.comp .snd))
    (rat_add.comp (rat_add.comp
      (rat_mul.comp (rat_abs.comp (ratBall_center.comp .fst)) (ratBall_radius.comp .snd))
      (rat_mul.comp (rat_abs.comp (ratBall_center.comp .snd)) (ratBall_radius.comp .fst)))
      (rat_mul.comp (ratBall_radius.comp .fst) (ratBall_radius.comp .snd)))

theorem ratBall_pow : Primrec₂ RatBall.pow :=
  (Primrec.nat_rec (.const (RatBall.point 1))
    (ratBall_mul.comp (Primrec.snd.comp .snd) .fst).to₂).of_eq
      (fun a n => by induction n with
        | zero => rfl
        | succ n ih => simp [RatBall.pow, ih])

theorem ratBall_invLower : Primrec₂ RatBall.invLower :=
  ratBall_mk.comp (rat_inv.comp (rat_max.comp .fst (ratBall_center.comp .snd)))
    (rat_div.comp (ratBall_radius.comp .snd) (rat_pow.comp .fst (.const 2)))

theorem ratBall_inv : Primrec RatBall.inv :=
  ratBall_mk.comp (rat_inv.comp ratBall_center)
    (rat_div.comp ratBall_radius <| rat_mul.comp (rat_abs.comp ratBall_center)
      (rat_sub.comp (rat_abs.comp ratBall_center) ratBall_radius))

theorem ratBall_invSafe : Primrec RatBall.invSafe :=
  (rat_lt.comp ratBall_radius (rat_abs.comp ratBall_center)).decide

theorem ratBall_expSum : Primrec₂ RatBall.expSum :=
  rat_sum_range (rat_div.comp rat_pow (rat_nat.comp (Primrec.nat_factorial.comp .snd)))

theorem ratBall_expIndex : Primrec₂ RatBall.expIndex :=
  Primrec.succ.comp (Primrec.nat_add.comp .snd
    (rat_natCeil.comp (rat_mul.comp (.const 2) (rat_abs.comp .fst))))

theorem ratBall_expError : Primrec₂ RatBall.expError :=
  rat_mul.comp (rat_div.comp (rat_pow.comp (rat_abs.comp .fst) .snd)
    (rat_nat.comp (Primrec.nat_factorial.comp .snd))) (.const 2)

theorem ratBall_exp : Primrec₂ RatBall.exp :=
  ratBall_mk.comp (ratBall_expSum.comp .fst ratBall_expIndex)
    (ratBall_expError.comp .fst ratBall_expIndex)

theorem ratBall_glue : Primrec₂ RatBall.glue :=
  Primrec.ite (rat_le.comp .fst (.const 0)) (.const (RatBall.point 0))
    (ratBall_exp.comp (rat_neg.comp (rat_inv.comp .fst)) .snd)

theorem ratBall_invPowMul :
    Primrec (fun p : ℕ × ℚ × ℕ => RatBall.invPowMul p.1 p.2.1 p.2.2) :=
  ratBall_mul.comp
    (ratBall_point.comp (rat_pow.comp (rat_inv.comp (Primrec.fst.comp .snd)) .fst))
    (ratBall_glue.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

theorem ratBall_invDenom : Primrec₂ RatBall.invDenom :=
  ratBall_invLower.comp (.const (1 / 9)) (ratBall_add.comp ratBall_glue
    (ratBall_glue.comp (rat_sub.comp (.const 1) .fst) .snd))

attribute [fun_prop] ratBall_center ratBall_radius ratBall_point ratBall_neg ratBall_inv
  ratBall_invSafe ratBall_invPowMul

@[fun_prop] theorem ratBall_mk_pair : Primrec (fun p : ℚ × ℚ => RatBall.mk p.1 p.2) :=
  ratBall_mk

@[fun_prop] theorem ratBall_add_pair : Primrec (fun p : RatBall × RatBall => p.1.add p.2) :=
  ratBall_add

@[fun_prop] theorem ratBall_mul_pair : Primrec (fun p : RatBall × RatBall => p.1.mul p.2) :=
  ratBall_mul

@[fun_prop] theorem ratBall_pow_pair : Primrec (fun p : RatBall × ℕ => p.1.pow p.2) :=
  ratBall_pow

@[fun_prop] theorem ratBall_invDenom_pair :
    Primrec (fun p : ℚ × ℕ => RatBall.invDenom p.1 p.2) := ratBall_invDenom

end Primrec
