import Blocks.Period

open Finset Real
open ArithmeticFunction hiding log id
open scoped Chebyshev
noncomputable section
namespace Blocks

def W (k p n : ℕ) : ℝ := Λ p * f k p n

def part (k : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ S, W k p n

def diag (k : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ S, W k p n ^ 2

def err (k : ℕ) : ℝ := (k:ℝ)^4 * (log k)^2

theorem small_weight {p k : ℕ} (h : p ∈ Icc 1 k) : Λ p ≤ log k := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  exact vonMangoldt_le_log.trans (log_le_log (by positivity) (by exact_mod_cast hu))

theorem sum_abs {S : Finset ℕ} {k : ℕ} (hs : S ⊆ Icc 1 k)
    {g : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hg : ∀ i ∈ S, |g i| ≤ a) :
    |∑ i ∈ S, g i| ≤ (k:ℝ) * a := by
  have hc : S.card ≤ k := by simpa [Nat.card_Icc] using card_le_card hs
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul S _ a hg).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

theorem log_nat_nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ log (k:ℝ) :=
  log_nonneg (by exact_mod_cast hk)

theorem mean_D (t L : ℕ) {k : ℕ} (hk : 0 < k) :
    |∑ i ∈ range L, D k (t+i)| ≤ (k:ℝ)^2 * log k := by
  unfold D
  rw [sum_comm, sq, mul_assoc]
  have hl := log_nat_nonneg hk
  apply sum_abs (Subset.rfl : Icc 1 k ⊆ Icc 1 k) (by positivity)
  intro p hp
  rw [← mul_sum, abs_mul, abs_of_nonneg vonMangoldt_nonneg, mul_comm]
  exact mul_le_mul ((mean_bound t k L (mem_Icc.mp hp).1).trans
    (by exact_mod_cast (mem_Icc.mp hp).2)) (small_weight hp)
    vonMangoldt_nonneg (by positivity)

theorem good_coprime {k p q : ℕ} (hp : p.Prime) (hb : k < p^2)
    (hq : q ≤ k) (hn : IsPrimePow q) (hne : q ≠ p) : Nat.Coprime p q := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  obtain ⟨r,a,hr,ha,rfl⟩ := (isPrimePow_nat_iff q).mp hn
  have he : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd)
  subst r
  have ht : 2 ≤ a := by
    by_contra! h
    exact hne (by rw [show a = 1 by omega, pow_one])
  exact hb.not_ge ((Nat.pow_le_pow_right hp.pos ht).trans hq)

theorem off_bound (t L : ℕ) {k p q : ℕ} (hpk : p ∈ Icc 1 k) (hqk : q ∈ Icc 1 k)
    (hp : p.Prime) (hb : k < p^2) (hne : q ≠ p) :
    |∑ i ∈ range L, W k p (t+i) * W k q (t+i)| ≤
      (k:ℝ)^2 * (log k)^2 := by
  by_cases hv : Λ q = 0
  · simp only [W, hv, zero_mul, mul_zero, sum_const_zero, abs_zero]
    positivity
  have hu := (mem_Icc.mp hpk).2
  have ⟨hql,hqu⟩ := mem_Icc.mp hqk
  have hc := good_coprime hp hb hqu (vonMangoldt_ne_zero_iff.mp hv) hne
  have h := cross_bound t k L hp.pos hql hc
  simp_rw [W, mul_mul_mul_comm (Λ p) _ (Λ q)]
  rw [← mul_sum, abs_mul, abs_of_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg),
    mul_comm, sq, sq]
  apply mul_le_mul
  · exact h.trans (mul_le_mul (by exact_mod_cast hu) (by exact_mod_cast hqu)
      (by positivity) (by positivity))
  · exact mul_le_mul (small_weight hpk) (small_weight hqk) vonMangoldt_nonneg
      (vonMangoldt_nonneg.trans (small_weight hpk))
  · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  · positivity

/-- After removing the diagonal, the mixed moment contributes only an endpoint error. -/
theorem mixed (t L : ℕ) {k : ℕ} {S T : Finset ℕ}
    (hs : S ⊆ T) (ht : T ⊆ Icc 1 k)
    (hg : ∀ p ∈ S, p.Prime ∧ k < p^2) :
    |∑ i ∈ range L, (part k S (t+i) * part k T (t+i) - diag k S (t+i))| ≤ err k := by
  have he (n : ℕ) : part k S n * part k T n - diag k S n =
      ∑ p ∈ S, ∑ q ∈ T.erase p, W k p n * W k q n := by
    unfold part diag
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    rw [← mul_sum, sq, ← mul_sub, sum_erase_eq_sub (hs hp)]
  simp_rw [he]
  rw [sum_comm]
  have hh : err k = (k:ℝ) * ((k:ℝ) * ((k:ℝ)^2 * (log k)^2)) := by unfold err; ring
  rw [hh]
  apply sum_abs (hs.trans ht) (by positivity)
  intro p hp
  rw [sum_comm]
  apply sum_abs ((erase_subset p T).trans ht) (by positivity)
  intro q hq
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  exact off_bound t L (ht (hs hp)) (ht hq) (hg p hp).1 (hg p hp).2 hne

theorem variance_bound (t L : ℕ) {k : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Icc 1 k) (hg : ∀ p ∈ S, p.Prime ∧ k < p^2) :
    (∑ i ∈ range L, diag k S (t+i)) - 3 * err k ≤ ∑ i ∈ range L, D k (t+i)^2 := by
  have h1 := (abs_le.mp (mixed t L hs (Subset.rfl : Icc 1 k ⊆ Icc 1 k) hg)).1
  have h2 := (abs_le.mp (mixed t L (Subset.rfl : S ⊆ S) hs hg)).2
  have he : part k (Icc 1 k) = D k := rfl
  rw [he, sum_sub_distrib] at h1
  rw [sum_sub_distrib] at h2
  have h3 : 0 ≤ ∑ i ∈ range L, (D k (t+i)^2 - 2 * (part k S (t+i) * D k (t+i))
      + part k S (t+i) * part k S (t+i)) := by
    apply sum_nonneg
    intro i _
    nlinarith only [sq_nonneg (D k (t+i) - part k S (t+i))]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h3
  linarith only [h1,h2,h3]

end Blocks
