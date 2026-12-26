import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset Real
open ArithmeticFunction hiding log id
open scoped Chebyshev
noncomputable section
namespace Blocks

/-- The block starts at n+1 and has length k. -/
def M (k n : ℕ) := (range k).lcm (fun i => n + i + 1)

def hits (k q n : ℕ) : ℕ := ∑ i ∈ range k, if q ∣ n + i + 1 then 1 else 0

def f (k q n : ℕ) : ℝ := hits k q n - (k : ℝ) / q

def D (k n : ℕ) : ℝ := ∑ q ∈ Icc 1 k, Λ q * f k q n

def baseline (k : ℕ) : ℝ := ∑ q ∈ Icc 1 k, Λ q * ((k : ℝ) / q - 1)

def P (k n : ℕ) : ℝ := ∑ i ∈ range k, log (n + i + 1 : ℕ)

theorem M_pos (k n : ℕ) : 0 < M k n := by
  exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _)

theorem hits_div (k q n : ℕ) : n / q + hits k q n = (n + k) / q := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [hits, sum_range_succ, ← add_assoc, ← hits, ih]
    rw [show n + k.succ = n + k + 1 from rfl, Nat.succ_div]

theorem hits_dichotomy (k n : ℕ) {q : ℕ} (hq : 0 < q) :
    hits k q n = k / q ∨ hits k q n = k / q + 1 := by
  have h := hits_div k q n
  rw [Nat.add_div hq] at h
  split at h <;> omega

theorem hits_large {k q : ℕ} (n : ℕ) (hkq : k < q) : hits k q n ≤ 1 := by
  have h := hits_dichotomy k n (show 0 < q by omega)
  rw [Nat.div_eq_of_lt hkq] at h
  omega

theorem hits_small {k q : ℕ} (n : ℕ) (hq : q ∈ Icc 1 k) : 0 < hits k q n := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have := Nat.div_pos hu hl
  have := hits_dichotomy k n hl
  omega

theorem hits_pos (k n q : ℕ) : 0 < hits k q n ↔ ∃ i ∈ range k, q ∣ n + i + 1 := by
  simp [hits, card_pos, Finset.Nonempty]

theorem dvd_M_iff (k n : ℕ) {q : ℕ} (hq : IsPrimePow q) :
    q ∣ M k n ↔ 0 < hits k q n := by
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  rw [hp.pow_dvd_iff_le_factorization (M_pos k n).ne', M, Finset.factorization_lcm
    (fun _ _ => Nat.succ_ne_zero _), Finset.le_sup_iff (show (⊥ : ℕ) < a from ha), hits_pos]
  exact exists_congr fun i => and_congr_right fun _ =>
    (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).symm

theorem log_sum_dvd {S : Finset ℕ} {a : ℕ} (ha : 0 < a) (hs : a.divisors ⊆ S) :
    log a = ∑ q ∈ S, Λ q * (if q ∣ a then (1:ℝ) else 0) := by
  have h : S.filter (· ∣ a) = a.divisors := by
    ext x
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, ha.ne'⟩, fun h => ⟨hs (Nat.mem_divisors.mpr h), h.1⟩⟩
  simp_rw [mul_ite, mul_one, mul_zero, ← sum_filter, h, vonMangoldt_sum]

theorem log_M (k n : ℕ) : log (M k n) = P k n - baseline k - D k n := by
  let S := (M k n).divisors ∪ Icc 1 k
  have hd : (M k n).divisors ⊆ S := subset_union_left
  have hs : Icc 1 k ⊆ S := subset_union_right
  have hp : P k n = ∑ q ∈ S, Λ q * hits k q n := by
    unfold P
    calc
      _ = ∑ i ∈ range k, ∑ q ∈ S, Λ q * (if q ∣ n+i+1 then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro i hi
        refine log_sum_dvd (Nat.succ_pos _) fun q hq => hd (Nat.mem_divisors.mpr
          ⟨dvd_trans (Nat.mem_divisors.mp hq).1 ?_, (M_pos k n).ne'⟩)
        exact Finset.dvd_lcm (f := fun i => n + i + 1) hi
      _ = _ := by
        rw [sum_comm]
        simp only [hits, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  have hl : log (M k n) =
      ∑ q ∈ S, Λ q * (if 0 < hits k q n then (1:ℝ) else 0) := by
    rw [log_sum_dvd (M_pos k n) hd]
    apply sum_congr rfl
    intro q _
    by_cases h : Λ q = 0
    · simp [h]
    · simp only [dvd_M_iff k n (vonMangoldt_ne_zero_iff.mp h)]
  have he : P k n - log (M k n) = baseline k + D k n := by
    rw [hp, hl, ← sum_sub_distrib, baseline, D, ← sum_add_distrib]
    refine Eq.trans (sum_subset hs (f := fun q =>
        Λ q * (hits k q n : ℝ) - Λ q * (if 0 < hits k q n then (1:ℝ) else 0)) ?_).symm ?_
    · intro q hq hq'
      have h : 0 < q := Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp ((mem_union.mp hq).resolve_right hq')).1 (M_pos k n)
      have := hits_large n (show k < q by rw [mem_Icc] at hq'; omega)
      by_cases hh : 0 < hits k q n
      · simp [show hits k q n = 1 by omega]
      · simp [show hits k q n = 0 by omega]
    · apply sum_congr rfl
      intro q hq
      rw [ite_eq_left (hits_small n hq), f]
      ring
  linarith

end Blocks
