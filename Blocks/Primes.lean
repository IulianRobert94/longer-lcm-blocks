import Blocks.Moments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Consecutive

open Finset Real
open ArithmeticFunction hiding log id
open scoped Chebyshev
noncomputable section
namespace Blocks

/-- The window k-h,...,k+h removes very little logarithmic prime weight. -/
def width (k : ℕ) := k / 100

def keep (k p : ℕ) : Prop :=
  2 * width k + 1 < p ∧ ¬ p ∣ (k + width k).choose (2 * width k + 1)

instance keepDecidable (k p : ℕ) : Decidable (keep k p) := by
  unfold keep
  infer_instance

def selected (k : ℕ) := k.primesLE.filter (keep k)

theorem log_choose {N r : ℕ} (hr : r ≤ N) :
    log (N.choose r) ≤ (N:ℝ) / 32 + 4 * (r:ℝ) := by
  have hc : 0 < (N.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have h : ((32:ℝ)⁻¹)^r * N.choose r ≤ ((32:ℝ)⁻¹ + 1)^N := by
    rw [add_pow]
    simpa only [one_pow, mul_one] using
      (single_le_sum (f := fun m => ((32:ℝ)⁻¹)^m * 1^(N-m) * (N.choose m : ℝ))
        (fun _ _ => by positivity) (show r ∈ range (N+1) from mem_range.mpr (by omega)))
  have ht := log_le_log (by positivity) h
  rw [log_mul (by positivity) hc.ne', log_pow, log_inv, log_pow] at ht
  have hu : log (32:ℝ) ≤ 4 := by
    rw [show (32:ℝ) = 2^5 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have hv : log ((32:ℝ)⁻¹ + 1) ≤ 1 / 32 := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 32⁻¹ + 1 by norm_num)
    linarith only [this]
  linarith only [ht, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) N)]

theorem log2_lb : (2:ℝ)/3 ≤ log 2 := by linarith only [log_two_gt_d9]

theorem log_lb {k : ℕ} (hk : 200 ≤ k) : 1 ≤ log k := by
  have h : (2:ℝ)^2 ≤ k := by exact_mod_cast (show 2^2 ≤ k by omega)
  have := log_le_log (by positivity) h
  rw [log_pow] at this
  norm_num at this
  linarith only [this, log2_lb]

theorem theta_bound {k : ℕ} (hk : 200 ≤ k) (hlarge : (100 * log (k:ℝ))^2 ≤ k) :
    (k:ℝ)/2 ≤ θ k := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hl := log_lb hk
  have hlog : 100 * log (k:ℝ) ≤ √k := (Real.le_sqrt (by linarith) (by positivity)).mpr hlarge
  have hs : √(k:ℝ) ≤ k := by
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [h1]⟩
  have hprod := mul_le_mul_of_nonneg_left hlog (sqrt_nonneg (k:ℝ))
  rw [← sq, sq_sqrt (by positivity)] at hprod
  have hlog' : log ((k:ℝ)+1) ≤ log 2 + log (k:ℝ) := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  linarith only [Chebyshev.theta_ge k, hlog', log_two_lt_d9,
    mul_le_mul_of_nonneg_left log2_lb (Nat.cast_nonneg (α := ℝ) k),
    hprod, hlog, hs, hl]

theorem theta_upper (r : ℕ) : θ r ≤ 2 * (r:ℝ) := by
  apply (Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ (r:ℝ))).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  linarith only [log_two_lt_d9]

theorem lost_weight {k r b : ℕ} (hb : 0 < b) :
    (∑ p ∈ k.primesLE with ¬(r < p ∧ ¬ p ∣ b), log p) ≤ 2 * (r:ℝ) + log b := by
  let T := k.primesLE.filter (fun p => ¬(r < p ∧ ¬ p ∣ b))
  have hs : T.filter (· ≤ r) ⊆ r.primesLE := by
    intro p hp
    obtain ⟨ht,hl⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl, (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2⟩
  have hu : (∑ p ∈ T with p ≤ r, log p) ≤ 2 * (r:ℝ) := by
    apply le_trans _ (theta_upper r)
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => log_natCast_nonneg i)
  have ht : T.filter (fun p => ¬p ≤ r) ⊆ b.divisors := by
    intro p hp
    obtain ⟨ht,hl⟩ := mem_filter.mp hp
    exact Nat.mem_divisors.mpr ⟨by
      by_contra hn
      exact (mem_filter.mp ht).2 ⟨lt_of_not_ge hl,hn⟩, hb.ne'⟩
  have hv : (∑ p ∈ T with ¬ p ≤ r, log p) ≤ log b := by
    calc
      _ = ∑ p ∈ T with ¬ p ≤ r, Λ p := by
        apply sum_congr rfl
        intro p hp
        exact (vonMangoldt_apply_prime
          (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).symm
      _ ≤ ∑ p ∈ b.divisors, Λ p :=
        sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => vonMangoldt_nonneg
      _ = _ := vonMangoldt_sum
  have he := sum_filter_add_sum_filter_not T (· ≤ r) (fun p => log p)
  exact he ▸ add_le_add hu hv

theorem weight_selected {k : ℕ} (hk : 200 ≤ k) (hlarge : (100 * log (k:ℝ))^2 ≤ k) :
    (k:ℝ)/4 ≤ ∑ p ∈ selected k, log p := by
  have hw : width k * 100 ≤ k := Nat.div_mul_le_self k 100
  have hr : 2 * width k + 1 ≤ k + width k := by omega
  have hd := lost_weight (k := k) (r := 2 * width k + 1) (Nat.choose_pos hr)
  have ht := log_choose hr
  push_cast at hd ht
  have hs : (k:ℝ)/2 ≤ ∑ p ∈ k.primesLE, log p := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact theta_bound hk hlarge
  have he := sum_filter_add_sum_filter_not k.primesLE (keep k) (fun p => log p)
  have hw' : (width k:ℝ) * 100 ≤ k := by exact_mod_cast hw
  have hk' : (200:ℝ) ≤ k := by exact_mod_cast hk
  have hx : (∑ p ∈ k.primesLE with ¬ keep k p, log p) ≤ (k:ℝ)/4 := by
    refine le_trans hd ?_
    linarith only [ht, hw', hk']
  unfold selected
  linarith only [hs,he,hx]

theorem selected_sub (k : ℕ) : selected k ⊆ Icc 1 k := by
  intro p hp
  have h := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  exact mem_Icc.mpr ⟨h.2.pos,h.1⟩

theorem selected_prime {k p : ℕ} (hk : 10000 ≤ k) (hp : p ∈ selected k) :
    p.Prime ∧ k < p^2 := by
  have hw : 2 * (k/100) + 1 < p := (mem_filter.mp hp).2.1
  have hp' : 100 ≤ p := by omega
  exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2, by
    nlinarith only [show k < 100*p by omega, Nat.mul_le_mul_right p hp']⟩

theorem avoid {k p : ℕ} (hk : 200 ≤ k) (hp : p ∈ selected k) (a : ℕ) :
    p*a < k - width k ∨ k + width k < p*a := by
  obtain ⟨hl,hn⟩ := (mem_filter.mp hp).2
  have hw : width k = k/100 := rfl
  have hr : 2 * width k + 1 ≤ k + width k := by omega
  by_contra! h
  apply hn
  rw [((Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).dvd_choose_iff hl hr]
  refine ⟨k+width k-p*a, by omega, ?_⟩
  rw [show k+width k-(k+width k-p*a) = p*a by omega]
  exact dvd_mul_right _ _

theorem f_lower {k p : ℕ} (hk : 200 ≤ k) (hp : p ∈ selected k) (n : ℕ) :
    (1:ℝ)/200 ≤ |f k p n| := by
  have h := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hp' : 0 < (p:ℝ) := by exact_mod_cast h.2.pos
  have hm : (width k : ℝ) * 200 ≥ p := by
    exact_mod_cast (show p ≤ width k * 200 by unfold width; omega)
  have hd : (width k:ℝ) ≤ |(p:ℝ) * hits k p n - k| := by
    rcases avoid hk hp (hits k p n) with hl | hu
    · have he : (p:ℝ) * hits k p n + width k ≤ k := by
        exact_mod_cast (show p * hits k p n + width k ≤ k by omega)
      exact le_trans (by linarith only [he]) (neg_le_abs _)
    · have he : (k:ℝ) + width k ≤ (p:ℝ) * hits k p n := by exact_mod_cast hu.le
      exact le_trans (by linarith only [he]) (le_abs_self _)
  apply le_of_mul_le_mul_left _ hp'
  have he : (p:ℝ) * f k p n = (p:ℝ) * hits k p n - k := by
    unfold f
    field_simp
  have hh : (p:ℝ) * |f k p n| = |(p:ℝ) * f k p n| := by rw [abs_mul, abs_of_pos hp']
  rw [hh, he]
  linarith only [hd,hm]

end Blocks
