import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S U : Finset ℝ², N ≤ S.card → U ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ*(S.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        4 ≤ (U.filter (fun p => p ∈ L)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c*S.card ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S U : Finset ℝ², N ≤ S.card → U ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ*(S.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (U.filter (fun p => p ∈ L)).card = 3) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c*S.card ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 := by
  intro hFour hThree δ hδ
  have hhalf : 0 < δ / 2 := by linarith
  obtain ⟨d1, c1, hc1, N1, hN1⟩ := hFour (δ / 2) hhalf
  obtain ⟨d2, c2, hc2, N2, hN2⟩ := hThree (δ / 2) hhalf
  refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
  intro S U hN hUS hcap A hA hlines
  classical
  let marked (L : AffineSubspace ℝ ℝ²) : ℕ := (U.filter (fun p => p ∈ L)).card
  let A4 := A.filter (fun L => 4 ≤ marked L)
  let A3 := A.filter (fun L => marked L = 3)
  have hdisj : Disjoint A4 A3 := by
    refine Finset.disjoint_left.mpr ?_
    intro L hL4 hL3
    have hge : 4 ≤ marked L := (Finset.mem_filter.mp hL4).2
    have heq : marked L = 3 := (Finset.mem_filter.mp hL3).2
    omega
  have hunion : A4 ∪ A3 = A := by
    ext L
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hL | hL
      · exact (Finset.mem_filter.mp hL).1
      · exact (Finset.mem_filter.mp hL).1
    · intro hL
      have h3 : 3 ≤ marked L := (hlines L hL).2
      rcases (show marked L = 3 ∨ 4 ≤ marked L by omega) with hEq | hGe
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hEq⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hGe⟩)
  have hsum : A4.card + A3.card = A.card := by
    simpa [hunion] using (Finset.card_union_of_disjoint hdisj).symm
  have hsumR : (A4.card : ℝ) + A3.card = A.card := by exact_mod_cast hsum
  let n : ℝ := S.card
  by_cases h4 : (δ / 2) * n ^ 2 ≤ (A4.card : ℝ)
  · obtain ⟨F, hF, hdeg, hgain⟩ := hN1 S U ((le_max_left _ _).trans hN) hUS hcap A4
      (by simpa [n] using h4) (by
        intro L hL
        have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
        exact ⟨(hlines L hLA).1, (Finset.mem_filter.mp hL).2⟩)
    refine ⟨F, hF, hdeg.trans (Nat.le_max_left _ _), ?_⟩
    have hmin : min c1 c2 * n ≤ c1 * n :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have hgain' : c1 * n ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card := by
      simpa [n] using hgain
    exact hmin.trans hgain'
  · have h3dens : (δ / 2) * n ^ 2 ≤ (A3.card : ℝ) := by
      have hlt : (A4.card : ℝ) < (δ / 2) * n ^ 2 := lt_of_not_ge h4
      have hA' : δ * n ^ 2 ≤ (A.card : ℝ) := by simpa [n] using hA
      linarith
    obtain ⟨F, hF, hdeg, hgain⟩ := hN2 S U ((le_max_right _ _).trans hN) hUS hcap A3
      (by simpa [n] using h3dens) (by
        intro L hL
        have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
        exact ⟨(hlines L hLA).1, (Finset.mem_filter.mp hL).2⟩)
    refine ⟨F, hF, hdeg.trans (Nat.le_max_right _ _), ?_⟩
    have hmin : min c1 c2 * n ≤ c2 * n :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have hgain' : c2 * n ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card := by
      simpa [n] using hgain
    exact hmin.trans hgain'

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2
