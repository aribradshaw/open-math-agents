import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-- Every integer from 2 through 11 is a prime power, except 6 and 10. -/
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n hn hle
  interval_cases n
  · left
    exact Nat.Prime.isPrimePow Nat.prime_two
  · left
    exact Nat.Prime.isPrimePow Nat.prime_three
  · left
    show IsPrimePow (2 ^ 2)
    exact IsPrimePow.pow (Nat.Prime.isPrimePow Nat.prime_two) (by decide)
  · left
    exact Nat.Prime.isPrimePow Nat.prime_five
  · right
    left
    rfl
  · left
    exact Nat.Prime.isPrimePow Nat.prime_seven
  · left
    show IsPrimePow (2 ^ 3)
    exact IsPrimePow.pow (Nat.Prime.isPrimePow Nat.prime_two) (by decide)
  · left
    show IsPrimePow (3 ^ 2)
    exact IsPrimePow.pow (Nat.Prime.isPrimePow Nat.prime_three) (by decide)
  · right
    right
    rfl
  · left
    exact Nat.Prime.isPrimePow Nat.prime_eleven
