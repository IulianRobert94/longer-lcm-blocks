import Blocks.Variance

open Finset Real
open ArithmeticFunction hiding log id
open scoped Chebyshev
noncomputable section
namespace Blocks

theorem P_diff {k n m : ℕ} (hk : 0 < k) (hm : k * m ≤ k * n + n) :
    P k m - P k n ≤ 1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold P
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ range k, (1:ℝ)/k := by
      apply sum_le_sum
      intro i _
      have hn : (0:ℝ) < ↑(n + i + 1) := by positivity
      have hm' : (0:ℝ) < ↑(m + i + 1) := by positivity
      rw [← log_div hm'.ne' hn.ne']
      apply (log_le_sub_one_of_pos (div_pos hm' hn)).trans
      rw [sub_le_iff_le_add, div_le_iff₀ hn]
      field_simp
      push_cast
      have he : (k:ℝ)*m ≤ (k:ℝ)*n + n := by exact_mod_cast hm
      linarith only [he, Nat.cast_nonneg (α := ℝ) i]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_range]
      field_simp

theorem extended (m k C H : ℕ) (h : m+k+C ≤ H) :
    log (M (k+C) m) ≤ log (M k m) + C * log (H:ℝ) := by
  induction C with
  | zero => simp
  | succ C ih =>
    have hu := ih (by omega)
    have he := Nat.lcm_le_mul (Nat.succ_pos (m + (k+C))) (M_pos (k+C) m)
    have eq : M (k+C.succ) m = Nat.lcm (m+(k+C)+1) (M (k+C) m) := by
      rw [Nat.add_succ, Nat.succ_eq_add_one, M, M, range_add_one, lcm_insert, lcm_eq_nat_lcm]
    have hm : (0:ℝ) < ↑(M (k+C.succ) m) := by exact_mod_cast M_pos _ _
    have ht : (0:ℝ) < ↑(M (k+C) m) := by exact_mod_cast M_pos _ _
    have hl := log_le_log hm (Nat.cast_le.mpr (eq.le.trans he))
    rw [Nat.cast_mul, log_mul (by positivity) ht.ne'] at hl
    have hh : log (m + (k+C) + 1 : ℕ) ≤ log (H:ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (show m + (k+C) + 1 ≤ H by omega))
    rw [Nat.cast_succ]
    linarith only [hh, hu, hl]

theorem Fits.extra {k C : ℕ} (hb : Fits k C) : C ≤ k := by
  have hc : (C:ℝ) ≤ ((C:ℝ)+1)^2 := by nlinarith
  have h1 : (C:ℝ) ≤ k := by
    refine le_trans hc (le_trans ?_ hb.budget.le)
    have ht := log_lb (show 200 ≤ k from le_trans (by norm_num) hb.big)
    have hp : (1:ℝ) ≤ 100000000 * log (k:ℝ) := by linarith
    linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ((C:ℝ)+1))]
  exact_mod_cast h1

theorem close_and_small {k C n m : ℕ} (hb : Fits k C) (hn : k^9 ≤ n)
    (hm : m < k^9 + 5 * length k) :
    k * m ≤ k * n + n ∧ m + k + C ≤ k^10 := by
  have hk := hb.big
  have hk' : 0 < k := by omega
  have h1 : k * (5 * length k) ≤ k^9 := by
    calc
      _ = 5 * k^7 := by unfold length; ring
      _ ≤ k^2 * k^7 := Nat.mul_le_mul_right _ (by nlinarith only [hk])
      _ = _ := by ring
  have h2 : length k ≤ k^9 := Nat.pow_le_pow_right hk' (by norm_num : 6 ≤ 9)
  have h3 : k ≤ k^9 := Nat.le_self_pow (by decide : 9 ≠ 0) k
  constructor
  · have h4 := Nat.mul_le_mul_left k (show m ≤ n + 5 * length k by omega)
    rw [mul_add] at h4
    omega
  · have h4 : 8 * k^9 ≤ k^10 := by
      rw [show (10:ℕ) = 9+1 by norm_num, pow_succ, mul_comm 8]
      exact Nat.mul_le_mul_left _ (by omega)
    have h5 := hb.extra
    omega

/-- A longer second block loses even after multiplication by k^(C+1). -/
theorem quantitative {k C : ℕ} (hb : Fits k C) :
    ∃ n m, k^9 ≤ n ∧ n + k < m ∧ m < k^9 + 5*k^6 ∧ m+k+C ≤ k^10 ∧
      k^(C+1) * M (k+C) m < M k n := by
  have hk := hb.big
  have hk' : 0 < k := by omega
  obtain ⟨n,m,hn,hs,hm,hd⟩ := separated (k^9) hb
  obtain ⟨hclose,hend⟩ := close_and_small hb hn hm
  refine ⟨n,m,hn,hs,hm,hend,?_⟩
  have he := extended m k C (k^10) hend
  rw [Nat.cast_pow, log_pow, log_M k m] at he
  norm_num only [Nat.cast_ofNat] at he
  have hp := P_diff hk' hclose
  have hx : (0:ℝ) < ↑(M (k+C) m) := by exact_mod_cast M_pos _ _
  have hy : (0:ℝ) < ↑(M k n) := by exact_mod_cast M_pos _ _
  have hz : (0:ℝ) < ↑(k^(C+1) * M (k+C) m) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    positivity
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [← log_lt_log_iff hz hy, Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) hx.ne',
    log_pow,Nat.cast_succ,log_M k n]
  have hl := log_lb (show 200 ≤ k by omega)
  unfold barrier at hd
  linarith only [hd, hp, he, hl, mul_nonneg (Nat.cast_nonneg (α := ℝ) C)
    (log_natCast_nonneg k)]

open Filter

theorem log_cost (A : ℝ) (ha : 0 < A) (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, A * (log (k:ℝ))^r < k := by
  have ht : Tendsto (fun k : ℕ => log (k:ℝ)^r / k) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_lt_const (show (0:ℝ) < 1 / A by positivity),
    eventually_gt_atTop 0] with k h hk
  rw [div_lt_div_iff₀ (by positivity) ha] at h
  linarith only [h]

theorem fits_eventually (C : ℕ) : ∀ᶠ k : ℕ in atTop, Fits k C := by
  filter_upwards [eventually_ge_atTop 10000,log_cost 10000 (by norm_num) 2,
    log_cost (100000000 * ((C:ℝ)+1)^2) (by positivity) 1] with k hk hs hb
  exact ⟨hk, by linarith only [hs], by simpa only [pow_one] using hb⟩

/-- Cambie's indexing has first entries x and y, with lengths k and k+C. -/
def block (x k : ℕ) : ℕ := (range k).lcm (fun i => x+i)

theorem M_eq (k n : ℕ) : M k n = block (n+1) k := by
  apply Finset.lcm_congr rfl
  intro i _
  omega

theorem cambie_all_large (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ x y : ℕ, 0 < x ∧ x+k < y ∧ y+k+C-1 ≤ k^10 ∧
      k^(C+1) * block y (k+C) < block x k := by
  filter_upwards [fits_eventually C] with k h
  obtain ⟨n,m,_,hs,_,he,hu⟩ := quantitative h
  rw [M_eq, M_eq] at hu
  exact ⟨n+1,m+1,by omega,by omega,by omega,hu⟩

/-- Stijn Cambie, arXiv:2410.09138, Conjecture 2. -/
theorem cambie_conjecture_two (C : ℕ) (_hC : 1 ≤ C) :
    ∃ k x y : ℕ, 0 < k ∧ 0 < x ∧ x < y ∧ x+k < y ∧ block y (k+C) < block x k := by
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (cambie_all_large C)).exists
  obtain ⟨x,y,hx,hs,_,hu⟩ := h
  exact ⟨k,x,y,hk,hx,by omega,hs,lt_of_le_of_lt (Nat.le_mul_of_pos_left _
    (by positivity : 0 < k^(C+1))) hu⟩

end Blocks
