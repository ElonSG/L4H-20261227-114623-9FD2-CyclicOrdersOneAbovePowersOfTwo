import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Totient

def wishpool_target_prop : Prop :=
  Set.Infinite {m : Nat | (∃ n : Nat, m = 2 ^ n + 1) ∧ Nat.Coprime m (Nat.totient m)}
