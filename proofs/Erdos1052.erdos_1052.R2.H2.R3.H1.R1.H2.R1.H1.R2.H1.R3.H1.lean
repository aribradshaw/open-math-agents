import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H1.R2.H1.R3.H1
-- Credit: @aribradshaw

lemma val_prod [Fact (Nat.Prime 2)] (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ S, f p ≠ 0) :
    padicValNat 2 (∏ p ∈ S, f p) = ∑ p ∈ S, padicValNat 2 (f p) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert q T hq ih =>
    have hfq : f q ≠ 0 := hf q (Finset.mem_insert_self q T)
    have hT : ∀ p ∈ T, f p ≠ 0 := fun p hp => hf p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq, Finset.sum_insert hq,
      padicValNat.mul hfq (Finset.prod_ne_zero_iff.mpr hT)]
    exact congrArg (fun n => padicValNat 2 (f q) + n) (ih hT)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2_H1_R3.H1 := by
  intro c a S hc ha hS heq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd_mem {p : ℕ} (hp : p ∈ S) : Odd p := by
    have hprime : p.Prime := (hS p hp).1
    have hnd : ¬ p ∣ 2 ^ a * c := (hS p hp).2
    have hne : p ≠ 2 := by
      intro h
      apply hnd
      rw [h]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
    exact hprime.odd_of_ne_two hne
  have hv_one {p : ℕ} (hp : p ∈ S) : 1 ≤ padicValNat 2 (1 + p) := by
    have htwo : 2 ∣ 1 + p := by
      rw [add_comm]
      exact even_iff_two_dvd.mp ((hodd_mem hp).add_odd odd_one)
    exact (padicValNat_dvd_iff_le (by omega : 1 + p ≠ 0)).mp (by simpa [pow_one] using htwo)
  have hc_pos : 0 < c := by
    obtain ⟨k, hk⟩ := hc
    omega
  have not_two_dvd_odd {n : ℕ} (hn : Odd n) : ¬ 2 ∣ n := by
    intro hd
    obtain ⟨k, hk⟩ := hn
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mpr hd
    omega
  have hvR : padicValNat 2 ((2 * (2 ^ a * c)) * ∏ p ∈ S, p) = a + 1 := by
    have hrw : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by
      rw [← mul_assoc, ← pow_succ']
    rw [hrw, mul_assoc]
    have hpow : padicValNat 2 (2 ^ (a + 1)) = a + 1 := by
      rw [padicValNat.pow, padicValNat_self, mul_one]
    have hc0 : padicValNat 2 c = 0 := padicValNat.eq_zero_of_not_dvd (not_two_dvd_odd hc)
    have hprod_ne : ∏ p ∈ S, p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => (hodd_mem hp).pos.ne')
    have hP : padicValNat 2 (∏ p ∈ S, p) = 0 := by
      rw [val_prod S (fun p => p) (fun p hp => (hodd_mem hp).pos.ne')]
      refine Finset.sum_eq_zero ?_
      intro p hp
      exact padicValNat.eq_zero_of_not_dvd (not_two_dvd_odd (hodd_mem hp))
    rw [padicValNat.mul (pow_ne_zero _ (by decide)) (mul_ne_zero hc_pos.ne' hprod_ne),
      hpow, padicValNat.mul hc_pos.ne' hprod_ne, hc0, hP]
  have hU : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ ((2 ^ a * c).factorization p))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    omega
  have hOne : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by omega)
  have hvL : padicValNat 2 ((∏ p ∈ (2 ^ a * c).primeFactors,
      (1 + p ^ ((2 ^ a * c).factorization p))) * ∏ p ∈ S, (1 + p)) = a + 1 := by
    rw [heq]
    exact hvR
  rw [padicValNat.mul hU hOne] at hvL
  have hsum : ∑ p ∈ S, padicValNat 2 (1 + p) = padicValNat 2 (∏ p ∈ S, (1 + p)) := by
    symm
    exact val_prod S (fun p => 1 + p) (fun p hp => by omega)
  have hcards : S.card ≤ ∑ p ∈ S, padicValNat 2 (1 + p) := by
    have hpt : ∑ p ∈ S, (1 : ℕ) ≤ ∑ p ∈ S, padicValNat 2 (1 + p) :=
      Finset.sum_le_sum (fun p hp => hv_one hp)
    have hcard : ∑ p ∈ S, (1 : ℕ) = S.card := (Finset.card_eq_sum_ones S).symm
    rw [← hcard]
    exact hpt
  have hrest : ∑ p ∈ S, padicValNat 2 (1 + p) ≤ a + 1 := by
    rw [hsum]
    omega
  exact le_trans hcards hrest
