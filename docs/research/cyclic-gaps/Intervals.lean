namespace CyclicOrders

/-- In every positive-step progression, the indices of bad points contain
a positive-step progression of their own. -/
def HasBadSubprogressions (Bad : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → ∃ b c : Nat, 0 < c ∧ ∀ k : Nat, Bad (a + d * (b + c * k))

/-- Refining a progression once per shift yields a progression of starts
of bad blocks of the requested length. -/
theorem badBlockSubprogression {Bad : Nat → Prop} (hBad : HasBadSubprogressions Bad)
    (a d : Nat) (hd : 0 < d) (K : Nat) :
    ∃ b c : Nat, 0 < c ∧ ∀ k j : Nat, j < K → Bad (a + d * (b + c * k) + j) := by
  induction K with
  | zero =>
      exact ⟨0, 1, Nat.zero_lt_one, fun _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ K ih =>
      obtain ⟨b, c, hc, holds⟩ := ih
      obtain ⟨e, f, hf, next⟩ := hBad (a + d * b + K) (d * c) (Nat.mul_pos hd hc)
      refine ⟨b + c * e, c * f, Nat.mul_pos hc hf, ?_⟩
      intro k j hj
      have reindex : (b + c * e) + c * f * k = b + c * (e + f * k) := by
        simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      rw [reindex]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · exact holds (e + f * k) j hj'
      · rw [hj']
        have shift : a + d * (b + c * (e + f * k)) + K =
            (a + d * b + K) + d * c * (e + f * k) := by
          simp only [Nat.mul_add, Nat.mul_assoc]
          ac_rfl
        rw [shift]
        exact next k

/-- Bad blocks of every finite length start arbitrarily far out. -/
theorem exists_badBlock {Bad : Nat → Prop} (hBad : HasBadSubprogressions Bad)
    (K L : Nat) :
    ∃ n : Nat, L ≤ n ∧ ∀ j : Nat, j < K → Bad (n + j) := by
  obtain ⟨b, c, _, holds⟩ := badBlockSubprogression hBad L 1 Nat.zero_lt_one K
  refine ⟨L + b, Nat.le_add_right L b, ?_⟩
  intro j hj
  simpa only [Nat.mul_zero, Nat.add_zero, Nat.one_mul] using holds 0 j hj

#print axioms badBlockSubprogression
#print axioms exists_badBlock

end CyclicOrders
