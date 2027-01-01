import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace CyclicOrders

private theorem pow_one_sub {R : Type*} [CommRing R] (x : R) (hx : x ^ 2 = 0) (t : ℕ) :
    (1 - x) ^ t = 1 - (t : R) * x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (t : R) * hx

/-- An odd exponent divisible by p lifts a divisor p of B + 1 to p². -/
theorem square_dvd_of_odd_multiple {B t p : ℕ} (ht : Odd t)
    (hpB : p ∣ B + 1) (hpt : p ∣ t) : p ^ 2 ∣ B ^ t + 1 := by
  let R := ZMod (p ^ 2)
  let x : R := (B : R) + 1
  have hx : x ^ 2 = 0 := by
    have hdvd : p ^ 2 ∣ (B + 1) ^ 2 := pow_dvd_pow_of_dvd hpB 2
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hzero
  have htx : (t : R) * x = 0 := by
    have hdvd : p ^ 2 ∣ t * (B + 1) := by
      rw [pow_two]
      exact Nat.mul_dvd_mul hpt hpB
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hzero
  have h := pow_one_sub x hx t
  have hx' : 1 - x = -(B : R) := by dsimp [x]; ring
  rw [hx', htx, sub_zero, ht.neg_pow] at h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -h

/-- The totient coprimality in the frozen target excludes prime squares. -/
theorem noncyclic_of_prime_square {m p : ℕ} (hp : p.Prime) (hsq : p ^ 2 ∣ m) :
    ¬ m.Coprime m.totient := by
  intro cyclic
  have hp₁ : p ∣ m := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  have hp₂ : p ∣ m.totient := by
    refine dvd_trans ?_ (Nat.totient_dvd_of_dvd hsq)
    rw [show (p ^ 2).totient = p * (p - 1) by simpa using Nat.totient_prime_pow_succ hp 1]
    exact dvd_mul_right _ _
  have h := Nat.dvd_gcd hp₁ hp₂
  rw [cyclic.gcd_eq_one] at h
  exact hp.ne_one (Nat.dvd_one.mp h)

end CyclicOrders
