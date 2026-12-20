/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/RapidForcing/ComputableProfiles.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Computability.RatBall
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.MathematicalPhysics.RapidForcing.FormulaCoding

open scoped Rat.ReducedPair

namespace OAI

section
open Encodable
open scoped BigOperators
namespace RapidForcing.EffectiveProfile
open EffectiveArithmetic

@[fun_prop] lemma computable_glueDiff : Computable glueDiff := by
  have h := computable_list_foldr (f := id)
    (h := fun (_ : GluePoly) (a : (ℚ × ℕ) × GluePoly) =>
      (a.1.1, a.1.2 + 2) :: (-(a.1.2 : ℚ) * a.1.1, a.1.2 + 1) :: a.2)
    (g := fun _ => ([] : GluePoly))
    (by fun_prop) (by fun_prop) (by unfold Computable₂; fun_prop)
  exact h.of_eq (fun p => by induction p <;> simp_all [glueDiff])

@[fun_prop] lemma computable_glueBound : Computable glueBound := by
  have h := computable_list_foldr (f := id)
    (h := fun (_ : GluePoly) (a : (ℚ × ℕ) × ℚ) => |a.1.1| * (a.1.2.factorial : ℚ) + a.2)
    (g := fun _ => (0 : ℚ))
    (by fun_prop) (by fun_prop) (by unfold Computable₂; fun_prop)
  exact h.of_eq (fun p => by induction p <;> simp_all [glueBound])

lemma computable_sum_range {A S : Type} [Primcodable A] [Primcodable S] [AddCommMonoid S]
    (hadd : Computable (fun p : S × S => p.1 + p.2))
    {n : A → ℕ} (hn : Computable n) {f : A → ℕ → S} (hf : Computable₂ f) :
    Computable (fun a => ∑ j ∈ Finset.range (n a), f a j) := by
  have h := Computable.nat_rec hn (Computable.const (0 : S))
    (h := fun a r => r.2 + f a r.1)
    (hadd.comp ((Computable.snd.comp Computable.snd).pair (hf.comp Computable.fst (Computable.fst.comp Computable.snd)))).to₂
  apply h.of_eq
  intro a
  induction n a <;> simp [Finset.sum_range_succ, *]

@[fun_prop] lemma computable_glueBall : Computable (fun p : GluePoly × ℚ × ℕ => glueBall p.1 p.2.1 p.2.2) := by
  have h := computable_list_foldr (f := fun p : GluePoly × ℚ × ℕ => p.1)
    (h := fun p (a : (ℚ × ℕ) × RatBall) => ((RatBall.point a.1.1).mul (RatBall.invPowMul a.1.2 p.2.1 p.2.2)).add a.2)
    (g := fun _ => RatBall.point 0)
    (by fun_prop) (by fun_prop) (by unfold Computable₂; fun_prop)
  exact h.of_eq (fun p => by induction p.1 <;> simp [glueBall, *])

@[fun_prop] lemma Expr.computable_bound : Computable Expr.bound := by
  have h := Expr.computable_recOn (e := id) Computable.id
    (c := fun _ q => |q|) (by unfold Computable₂; fun_prop)
    (l := fun _ p => glueBound p) (by unfold Computable₂; fun_prop)
    (r := fun _ p => glueBound p) (by unfold Computable₂; fun_prop)
    (d := fun _ n => (9 : ℚ) ^ n) (by unfold Computable₂; fun_prop)
    (a := fun _ p => p.2.2.1 + p.2.2.2) (by unfold Computable₂; fun_prop)
    (m := fun _ p => p.2.2.1 * p.2.2.2) (by unfold Computable₂; fun_prop)
  exact h.of_eq (fun e => by induction e <;> simp_all only [id_eq, bound])

@[fun_prop] lemma Expr.computable_diff : Computable Expr.diff := by
  have h := Expr.computable_recOn (e := id) Computable.id
    (c := fun _ _ => Expr.const 0) (by unfold Computable₂; fun_prop)
    (l := fun _ p => Expr.left (glueDiff p)) (by unfold Computable₂; fun_prop)
    (r := fun _ p => Expr.mul (.const (-1)) (.right (glueDiff p))) (by unfold Computable₂; fun_prop)
    (d := fun _ n => Expr.mul (.mul (.const (-(n : ℚ)))
      (.add (.left (glueDiff [(1, 0)])) (.mul (.const (-1)) (.right (glueDiff [(1, 0)])))))
      (.invDen (n + 1))) (by unfold Computable₂; fun_prop)
    (a := fun _ p => Expr.add p.2.2.1 p.2.2.2) (by unfold Computable₂; fun_prop)
    (m := fun _ p => Expr.add (.mul p.2.2.1 p.2.1) (.mul p.1 p.2.2.2)) (by unfold Computable₂; fun_prop)
  exact h.of_eq (fun e => by induction e <;> simp_all only [id_eq, diff])

@[fun_prop] lemma Expr.computable_numeric : Computable (fun p : Expr × ℚ × ℕ => p.1.numeric p.2.1 p.2.2) := by
  have h := Expr.computable_recOn (e := fun p : Expr × ℚ × ℕ => p.1) (by fun_prop)
    (c := fun _ q => RatBall.point q) (by unfold Computable₂; fun_prop)
    (l := fun a p => glueBall p a.2.1 a.2.2) (by unfold Computable₂; fun_prop)
    (r := fun a p => glueBall p (1 - a.2.1) a.2.2) (by unfold Computable₂; fun_prop)
    (d := fun a n => (RatBall.invDenom a.2.1 a.2.2).pow n) (by unfold Computable₂; fun_prop)
    (a := fun _ p => p.2.2.1.add p.2.2.2) (by unfold Computable₂; fun_prop)
    (m := fun _ p => p.2.2.1.mul p.2.2.2) (by unfold Computable₂; fun_prop)
  exact h.of_eq (fun p => by induction p.1 <;> simp [numeric, *])

lemma Expr.partrec_approx : Partrec (fun p : Expr × ℚ × ℚ => p.1.approx p.2.1 p.2.2) := by
  apply Partrec.rfindOpt
  unfold Computable₂
  fun_prop
end RapidForcing.EffectiveProfile

end

end OAI
