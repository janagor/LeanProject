-- `=` states mathematical equality; `rfl` proves this by computation.
theorem one_add_one : (1 : Nat) + 1 = 2 := by
  rfl

-- Swapping the last two numbers does not change the sum.
theorem swap_last_two (a b c : Nat) : (a + b) + c = (a + c) + b := by
  -- Regroup the left side as a + (b + c).
  rw [Nat.add_assoc]
  -- Swap b and c inside the parentheses.
  rw [Nat.add_comm b c]
  -- Regroup back to (a + c) + b.
  rw [← Nat.add_assoc]
