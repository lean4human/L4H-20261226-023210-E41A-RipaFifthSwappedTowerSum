import Mathlib.Data.Nat.Hyperoperation
import Mathlib.Data.Finset.Card

def interchangedTowerSum (x y : ℕ) : ℕ :=
  hyperoperation 4 x y + hyperoperation 4 y x

def isInterchangedSum (n : ℕ) : Prop :=
  ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ interchangedTowerSum x y = n

def wishpool_target_prop : Prop :=
  let t := interchangedTowerSum 2 5
  t = 2 ^ 65536 + 3125 ∧
  10 ^ 19728 ≤ t ∧ t < 10 ^ 19729 ∧
  ∃ lower : Finset ℕ, lower.card = 4 ∧
    ∀ n : ℕ, n ∈ lower ↔ n < t ∧ isInterchangedSum n
