import PrimeSquare
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace CyclicOrders

private theorem orderOdd {n : ℕ} (hn : 0 < n) : Odd (2 ^ n + 1) :=
  (even_iff_two_dvd.mpr (dvd_pow_self 2 hn.ne')).add_one

/-- Every positive-step progression has an exponent whose order has a prime
factor outside the prime divisors of the step. -/
theorem freshPrimeInProgression (a d : ℕ) (hd : 0 < d) :
    ∃ i p : ℕ, 0 < a + d * i ∧ p.Prime ∧ p ∣ (2 ^ (a + d * i) + 1) ∧ ¬ p ∣ d := by
  obtain ⟨v, r, hr, hdForm⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  let b := a + d
  let y := 2 ^ b + 1
  let M := y * r
  have hb : 0 < b := by dsimp [b]; omega
  have hy : Odd y := orderOdd hb
  have hM : 0 < M := Nat.mul_pos (Nat.succ_pos _) hr.pos
  let i := 1 + M.totient
  let n := a + d * i
  have hn : n = b + M.totient * d := by dsimp [n, i, b]; ring
  have hbn : b < n := by
    rw [hn]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.totient_pos.mpr hM) hd)
  have hpow : 2 ^ b ≡ 2 ^ n [MOD M] := by
    have hbase : (2 : ℕ).Coprime M := (hy.mul hr).coprime_two_left
    have hperiod := (Nat.ModEq.pow_totient hbase).pow d
    rw [← pow_mul, one_pow] at hperiod
    rw [hn, show 2 ^ (b + M.totient * d) = 2 ^ b * 2 ^ (M.totient * d) by rw [pow_add]]
    simpa only [mul_one] using (hperiod.mul_left (2 ^ b)).symm
  have hle : y ≤ 2 ^ n + 1 := by
    dsimp [y]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hbn.le) 1
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp (hpow.add_right 1)
  have hfac : 2 ^ n + 1 = y * (1 + r * k) := by
    calc
      2 ^ n + 1 = y + (2 ^ n + 1 - y) := by omega
      _ = y * (1 + r * k) := by rw [hk]; dsimp [M]; ring
  have hq : 1 < 1 + r * k := by
    have hgt := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hbn
    by_contra! hh
    have hh' : 1 + r * k = 1 := by omega
    rw [hh', mul_one] at hfac
    dsimp [y] at hfac
    omega
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : 1 + r * k ≠ 1)
  have hpn : p ∣ 2 ^ n + 1 := hfac ▸ dvd_mul_of_dvd_right hpq y
  have hpr : ¬ p ∣ r := by
    intro hh
    have hone := Nat.dvd_sub hpq (dvd_mul_of_dvd_left hh k)
    exact hp.ne_one (Nat.dvd_one.mp (by simpa using hone))
  have hp2 : ¬ p ∣ 2 := by
    intro hh
    have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
    exact (Nat.not_even_iff_odd.mpr (orderOdd (hb.trans hbn)))
      (even_iff_two_dvd.mpr (heq ▸ hpn))
  refine ⟨i, p, by omega, hp, hpn, ?_⟩
  rw [hdForm]
  intro hpd
  exact (hp.dvd_mul.mp hpd).elim (fun h => hp2 (hp.dvd_of_dvd_pow h)) hpr

/-- Contains a whole progression of noncyclic orders even after fixing the
initial residue and step of the exponents. -/
theorem noncyclicSubprogression (a d : ℕ) (hd : 0 < d) :
    ∃ b c : ℕ, 0 < c ∧ ∀ k : ℕ,
      let n := a + d * (b + c * k)
      ¬ (2 ^ n + 1).Coprime (2 ^ n + 1).totient := by
  obtain ⟨i, p, hn, hp, hpn, hpd⟩ := freshPrimeInProgression a d hd
  let n := a + d * i
  have hp2 : ¬ p ∣ 2 := by
    intro hh
    have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
    exact (Nat.not_even_iff_odd.mpr (orderOdd hn)) (even_iff_two_dvd.mpr (heq ▸ hpn))
  have hpStep : p.Coprime (2 * d) := hp.coprime_iff_not_dvd.mpr (fun h =>
    (hp.dvd_mul.mp h).elim hp2 hpd)
  let w := p ^ (2 * d).totient
  have hw : 0 < w := pow_pos hp.pos _
  have hpw : p ∣ w := dvd_pow_self p (Nat.totient_pos.mpr (by omega)).ne'
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ w from hw)).mp
    (Nat.ModEq.pow_totient hpStep).symm
  have hrepr : w = 1 + 2 * d * u := by omega
  let b := i + n * 2 * u
  let c := n * 2 * p
  refine ⟨b, c, Nat.mul_pos (Nat.mul_pos hn (by decide)) hp.pos, ?_⟩
  intro k
  change ¬ (2 ^ (a + d * (b + c * k)) + 1).Coprime
    (2 ^ (a + d * (b + c * k)) + 1).totient
  intro hcyclic
  let t := w + 2 * d * p * k
  have hot : Odd t := by
    refine ⟨d * (u + p * k), ?_⟩
    dsimp [t]
    rw [hrepr]
    ring
  have hpt : p ∣ t := by
    exact Nat.dvd_add hpw ⟨2 * d * k, by ring⟩
  have heq : a + d * (b + c * k) = n * t := by
    dsimp [b, c, t]
    rw [hrepr]
    calc
      a + d * (i + n * 2 * u + n * 2 * p * k) =
          (a + d * i) + n * (2 * d * u + 2 * d * p * k) := by ring
      _ = _ := by change n + _ = _; ring
  rw [heq, pow_mul] at hcyclic
  exact noncyclic_of_prime_square hp (square_dvd_of_odd_multiple hot hpn hpt) hcyclic

end CyclicOrders
