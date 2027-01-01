import Target
import Progressions
import Intervals

namespace CyclicOrders

/-- The bad exponents contain arbitrarily long consecutive blocks above
any specified threshold. The order predicate is the one in the frozen target. -/
theorem consecutive_noncyclic_exponents (length lower : ℕ) :
    ∃ n : ℕ, lower ≤ n ∧ ∀ j : ℕ, j < length →
      ¬ (2 ^ (n + j) + 1).Coprime (2 ^ (n + j) + 1).totient := by
  have hBad : HasBadSubprogressions (fun n => ¬ (2 ^ n + 1).Coprime (2 ^ n + 1).totient) := by
    intro a d hd
    exact noncyclicSubprogression a d hd
  exact exists_badBlock hBad length lower

end CyclicOrders

#print axioms CyclicOrders.consecutive_noncyclic_exponents

/-- A small explicit block checked by exact prime-square divisibility. -/
theorem three_noncyclic_orders_from_exponent_sixty_eight (j : ℕ) (hj : j < 3) :
    ¬ (2 ^ (68 + j) + 1).Coprime (2 ^ (68 + j) + 1).totient := by
  interval_cases j
  · exact CyclicOrders.noncyclic_of_prime_square (p := 17) (by decide) (by norm_num)
  · exact CyclicOrders.noncyclic_of_prime_square (p := 3) (by decide) (by norm_num)
  · exact CyclicOrders.noncyclic_of_prime_square (p := 5) (by decide) (by norm_num)
