import Blocks.Primes

open Finset Real
open ArithmeticFunction hiding log id
open scoped Chebyshev
noncomputable section
namespace Blocks

def barrier (k C : ℕ) : ℝ := 16 * ((C:ℝ) + 1) * log k

def length (k : ℕ) := k^6

structure Fits (k C : ℕ) : Prop where
  big : 10000 ≤ k
  scale : (100 * log (k:ℝ))^2 ≤ k
  budget : 100000000 * ((C:ℝ) + 1)^2 * log k < k

theorem log_le_k (k : ℕ) (hk : 0 < k) : log (k:ℝ) ≤ k :=
  (log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ))).trans (by linarith)

theorem diag_lower (n : ℕ) {k : ℕ} (hk : 10000 ≤ k) (hlarge : (100 * log (k:ℝ))^2 ≤ k) :
    (k:ℝ) * log k / 320000 ≤ diag k (selected k) n := by
  have ht := weight_selected (by omega : 200 ≤ k) hlarge
  calc
    _ ≤ (∑ p ∈ selected k, log p) * (log k / 80000) := by
      have hh := mul_le_mul_of_nonneg_right ht (log_natCast_nonneg k)
      linarith only [hh]
    _ ≤ _ := by
      unfold diag
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      obtain ⟨hl,hu⟩ := selected_prime hk hp
      have hlog : log k ≤ 2 * log p := by
        have h : (k : ℝ) ≤ (p:ℝ)^2 := by exact_mod_cast hu.le
        have hh := log_le_log (by exact_mod_cast (show 0 < k by omega)) h
        rw [log_pow] at hh
        norm_num at hh
        exact hh
      have hs : ((1:ℝ)/200)^2 ≤ f k p n ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/200)]
        exact f_lower (by omega) hp n
      rw [W, vonMangoldt_apply_prime hl, mul_pow]
      linarith only [mul_le_mul_of_nonneg_left hlog (log_natCast_nonneg p),
        mul_le_mul_of_nonneg_left hs (sq_nonneg (log p))]

theorem length_pos {k : ℕ} (hk : 0 < k) : 0 < length k := by unfold length; positivity

theorem error_small {k : ℕ} (hk : 0 < k) : err k ≤ length k := by
  unfold err length
  push_cast
  calc
    _ ≤ (k:ℝ)^4 * (k:ℝ)^2 := by
      have := log_natCast_nonneg k
      gcongr
      exact log_le_k k hk
    _ = _ := by ring

theorem length_mean (t : ℕ) {k : ℕ} (hk : 0 < k) :
    |∑ i ∈ range (length k), D k (t+i)| ≤ length k := by
  refine (mean_D t _ hk).trans ?_
  unfold length
  push_cast
  calc
    _ ≤ (k:ℝ)^2 * k := mul_le_mul_of_nonneg_left (log_le_k k hk) (by positivity)
    _ = (k:ℝ)^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hk) (by norm_num)

theorem Fits.saving {k C : ℕ} (hb : Fits k C) :
    barrier k C ^ 2 + 3 < (k:ℝ) * log k / 320000 := by
  have hl := log_lb (show 200 ≤ k from le_trans (by norm_num) hb.big)
  have he : (1:ℝ) ≤ ((C:ℝ)+1) * log k :=
    one_le_mul_of_one_le_of_one_le (by simp) hl
  have hf : (1:ℝ)^2 ≤ (((C:ℝ)+1) * log k)^2 := by gcongr
  have hh := mul_lt_mul_of_pos_right hb.budget (show 0 < log (k:ℝ) by linarith)
  unfold barrier
  linarith only [hh, hf]

theorem big_point (t : ℕ) {k C : ℕ} (hb : Fits k C) :
    ∃ i ∈ range (length k), barrier k C < |D k (t+i)| := by
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hb.big
  have hw := length_pos hk
  have hv := variance_bound t (length k) (selected_sub k)
    (fun p hp => selected_prime hb.big hp)
  have hdiag : (length k:ℝ) * ((k:ℝ) * log k / 320000) ≤
      ∑ i ∈ range (length k), diag k (selected k) (t+i) := by
    simpa only [sum_const, nsmul_eq_mul, card_range] using
      sum_le_sum (s := range (length k)) (fun i _ => diag_lower (t+i) hb.big hb.scale)
  by_contra! h
  have hsmall : (∑ i ∈ range (length k), D k (t+i)^2) ≤ (length k:ℝ) * barrier k C ^ 2 := by
    have hu := sum_le_card_nsmul (range (length k)) (fun i => D k (t+i)^2)
      (barrier k C ^ 2) (fun i hi => sq_le_sq.mpr ((h i hi).trans (le_abs_self _)))
    simpa only [card_range, nsmul_eq_mul] using hu
  linarith only [hv, hdiag, hsmall, error_small hk,
    mul_lt_mul_of_pos_left hb.saving (show 0 < (length k:ℝ) by positivity)]

theorem mean_points (t : ℕ) {k : ℕ} (hk : 0 < k) :
    (∃ i ∈ range (length k), D k (t+i) ≤ 1) ∧
    (∃ j ∈ range (length k), -1 ≤ D k (t+j)) := by
  have hne : (range (length k)).Nonempty := ⟨0,mem_range.mpr (length_pos hk)⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (length_mean t hk)
  constructor
  · by_contra! h
    have he := sum_lt_sum_of_nonempty hne h
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at he
    exact hu.not_gt he
  · by_contra! h
    have he := sum_lt_sum_of_nonempty hne h
    simp only [sum_const, card_range, nsmul_eq_mul, mul_neg, mul_one] at he
    exact hl.not_gt he

theorem separated (X : ℕ) {k C : ℕ} (hb : Fits k C) :
    ∃ n m, X ≤ n ∧ n + k < m ∧ m < X + 5 * length k ∧
      barrier k C - 1 < D k m - D k n := by
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hb.big
  have hL : k ≤ length k := Nat.le_self_pow (by decide : 6 ≠ 0) k
  obtain ⟨i,hi,hu⟩ := big_point (X + 2 * length k) hb
  rw [mem_range] at hi
  rcases lt_abs.mp hu with hp | hn
  · obtain ⟨j,hj,h⟩ := (mean_points X hk).1
    rw [mem_range] at hj
    exact ⟨X+j,X+2*length k+i,by omega,by omega,by omega,by linarith only [hp,h]⟩
  · obtain ⟨j,hj,h⟩ := (mean_points (X + 4*length k) hk).2
    rw [mem_range] at hj
    exact ⟨X+2*length k+i,X+4*length k+j,by omega,by omega,by omega,by linarith only [hn,h]⟩

end Blocks
