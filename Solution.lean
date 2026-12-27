/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open scoped ArithmeticFunction.sigma
open Filter Real

/--
We say that $a,b\in \mathbb{N}$ are an amicable pair if $\sigma(a)=\sigma(b)=a+b$.
-/
@[mk_iff]
structure IsAmicable (a b : ℕ) : Prop where
  left : σ 1 a = a + b
  right : σ 1 b = a + b
  ne : a ≠ b

namespace Erdos830

open scoped Classical in
/--
Let $A(x)$ count the number of amicable pairs $1\leq a\leq b\leq x$.
-/
noncomputable abbrev A (x : ℝ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card

section Helpers

open ArithmeticFunction vonMangoldt

/-- Elementary bound: for any `u : ℝ`, `u * exp (-u) ≤ 2 * (exp (-(u/2)) - exp (-u))`. -/
private lemma mul_exp_neg_le_two_sub (u : ℝ) :
    u * rexp (-u) ≤ 2 * (rexp (-(u / 2)) - rexp (-u)) := by
  have h1 : u / 2 + 1 ≤ rexp (u / 2) := Real.add_one_le_exp (u / 2)
  have h2 : u / 2 ≤ rexp (u / 2) - 1 := by linarith
  have hpos : 0 < rexp (-u) := Real.exp_pos (-u)
  have h3 : u / 2 * rexp (-u) ≤ (rexp (u / 2) - 1) * rexp (-u) :=
    mul_le_mul_of_nonneg_right h2 hpos.le
  have hexp : rexp (u / 2) * rexp (-u) = rexp (-(u / 2)) := by
    rw [← Real.exp_add]; ring_nf
  linarith

/-- Dyadic telescoping sum: for any `u₀ ≥ 0` and `K : ℕ`,
`∑ k ∈ Finset.range K, (2^k * u₀) * exp (-(2^k * u₀)) ≤ 2`. -/
private lemma dyadic_mul_exp_neg_sum_le_two {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k * u₀) * rexp (-((2 : ℝ) ^ k * u₀)) ≤ 2 := by
  have hstep : ∀ k : ℕ,
      ((2 : ℝ) ^ k * u₀) * rexp (-((2 : ℝ) ^ k * u₀)) ≤
        2 * (rexp (-((2 : ℝ) ^ k * u₀ / 2)) - rexp (-((2 : ℝ) ^ k * u₀))) := fun k ↦
    mul_exp_neg_le_two_sub ((2 : ℝ) ^ k * u₀)
  calc ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k * u₀) * rexp (-((2 : ℝ) ^ k * u₀))
      ≤ ∑ k ∈ Finset.range K,
          2 * (rexp (-((2 : ℝ) ^ k * u₀ / 2)) - rexp (-((2 : ℝ) ^ k * u₀))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = 2 * ∑ k ∈ Finset.range K,
          (rexp (-((2 : ℝ) ^ k * u₀ / 2)) - rexp (-((2 : ℝ) ^ k * u₀))) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        induction K with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ]
          cases n with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
            have h1 : rexp (-(u₀ / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have h2 : 0 ≤ rexp (-u₀) := (Real.exp_pos _).le
            linarith
          | succ m =>
            have htele : ∑ k ∈ Finset.range (m + 1),
                (rexp (-((2 : ℝ) ^ k * u₀ / 2)) - rexp (-((2 : ℝ) ^ k * u₀))) =
                rexp (-(u₀ / 2)) - rexp (-((2 : ℝ) ^ m * u₀)) := by
              clear ih
              induction m with
              | zero => simp
              | succ j ihj =>
                rw [Finset.sum_range_succ, ihj]
                have hpow : (2 : ℝ) ^ (j + 1) * u₀ / 2 = (2 : ℝ) ^ j * u₀ := by
                  rw [pow_succ]; ring
                rw [hpow]
                ring
            rw [htele]
            have hpow : (2 : ℝ) ^ (m + 1) * u₀ / 2 = (2 : ℝ) ^ m * u₀ := by
              rw [pow_succ]; ring
            rw [hpow]
            have h1 : rexp (-(u₀ / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have h2 : 0 ≤ rexp (-((2 : ℝ) ^ (m + 1) * u₀)) := (Real.exp_pos _).le
            linarith
    _ = 2 := mul_one 2

/-- **Dirichlet's divergence of prime reciprocals in an arithmetic progression**:
for `q ≠ 0` and a unit `a : ZMod q`, the sum `∑_{p ≡ a (mod q)} 1 / p` diverges. -/
private lemma not_summable_prime_inv_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ ↦ if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0) := by
  intro hS
  set S : ℝ := ∑' n : ℕ, if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun n ↦ by
    split_ifs <;> positivity
  obtain ⟨C', hC'⟩ := LSeries_residueClass_lower_bound ha
  have hnonp_sum : Summable (fun n : ℕ ↦ (if n.Prime then 0 else residueClass a n) / (n : ℝ)) :=
    summable_residueClass_non_primes_div a
  set B : ℝ := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  have hB_nonneg : 0 ≤ B := tsum_nonneg fun n ↦ by
    apply div_nonneg
    · split_ifs
      · exact le_rfl
      · exact residueClass_nonneg a n
    · exact Nat.cast_nonneg n
  have hqpos : (0 : ℝ) < (q.totient : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))))
  -- Choose K large enough that K / φ(q) > |C'| + B + 2 * S
  obtain ⟨K, hK⟩ := exists_nat_gt ((|C'| + B + 2 * S) * (q.totient : ℝ))
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    subst hK0
    simp only [Nat.cast_zero] at hK
    have : 0 ≤ (|C'| + B + 2 * S) * (q.totient : ℝ) := by positivity
    linarith
  -- Define dyadic offsets t_k = 2^k / 2^K ∈ (0, 1]
  let t : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k / (2 : ℝ) ^ K
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_le_one : ∀ k ∈ Finset.range K, t k ≤ 1 := by
    intro k hk
    dsimp [t]
    rw [div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hk).le
  have ht_sum_le : ∑ k ∈ Finset.range K, t k ≤ 1 := by
    dsimp [t]
    rw [← Finset.sum_div]
    rw [div_le_one (by positivity)]
    have hgeom : ∑ k ∈ Finset.range K, (2 : ℝ) ^ k = (2 : ℝ) ^ K - 1 := by
      have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) K
      linarith
    linarith
  -- For each k < K, compare lower bound and upper bound at x_k = 1 + t k
  have hterm_le : ∀ k ∈ Finset.range K,
      (q.totient : ℝ)⁻¹ - t k * C' ≤
        t k * (∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + t k)) +
        t k * B := by
    intro k hk
    have htk : 0 < t k := ht_pos k
    have hx_mem : 1 + t k ∈ Set.Ioc 1 2 := ⟨by linarith, by linarith [ht_le_one k hk]⟩
    have hlb := hC' hx_mem
    have hsub : 1 + t k - 1 = t k := by ring
    rw [hsub] at hlb
    have hmul := mul_le_mul_of_nonneg_left hlb htk.le
    have hlhs : t k * ((q.totient : ℝ)⁻¹ / t k - C') = (q.totient : ℝ)⁻¹ - t k * C' := by
      field_simp [htk.ne']
    rw [hlhs] at hmul
    -- Split the tsum into prime and non-prime parts
    have hsum_all : Summable (fun n : ℕ ↦ residueClass a n / (n : ℝ) ^ (1 + t k)) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx_mem.1)
    have hsum_p : Summable (fun n : ℕ ↦ (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + t k)) := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum_all
      · apply div_nonneg
        · split_ifs
          · exact residueClass_nonneg a n
          · exact le_rfl
        · positivity
      · apply div_le_div_of_nonneg_right _ (by positivity)
        split_ifs
        · exact le_rfl
        · exact residueClass_nonneg a n
    have hsum_np : Summable (fun n : ℕ ↦ (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ (1 + t k)) := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum_all
      · apply div_nonneg
        · split_ifs
          · exact le_rfl
          · exact residueClass_nonneg a n
        · positivity
      · apply div_le_div_of_nonneg_right _ (by positivity)
        split_ifs
        · exact residueClass_nonneg a n
        · exact le_rfl
    have hsplit : ∑' n : ℕ, residueClass a n / (n : ℝ) ^ (1 + t k) =
        (∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + t k)) +
        (∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ (1 + t k)) := by
      rw [← hsum_p.tsum_add hsum_np]
      congr 1; ext n
      split_ifs <;> ring
    have hnp_le : ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ (1 + t k) ≤ B := by
      refine hsum_np.tsum_le_tsum (fun n ↦ ?_) hnonp_sum
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · apply div_le_div_of_nonneg_left
        · split_ifs
          · exact le_rfl
          · exact residueClass_nonneg a n
        · exact Nat.cast_pos.mpr hn
        · conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    rw [hsplit, mul_add] at hmul
    linarith [mul_le_mul_of_nonneg_left hnp_le htk.le]
  -- Sum over k ∈ range K
  have hsum_ineq :
      (K : ℝ) * (q.totient : ℝ)⁻¹ - (∑ k ∈ Finset.range K, t k) * C' ≤
        (∑ k ∈ Finset.range K,
          t k * (∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + t k))) +
        (∑ k ∈ Finset.range K, t k) * B := by
    have h := Finset.sum_le_sum hterm_le
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul] at h
    exact h
  -- Bound the prime double sum by 2 * S
  have hprime_bound :
      ∑ k ∈ Finset.range K,
        t k * (∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + t k)) ≤ 2 * S := by
    have hsumm_k : ∀ k ∈ Finset.range K,
        Summable (fun n : ℕ ↦ t k * ((if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + t k))) := by
      intro k _
      apply Summable.mul_left
      have hsum_all : Summable (fun n : ℕ ↦ residueClass a n / (n : ℝ) ^ (1 + t k)) :=
        LSeries.summable_real_of_abscissaOfAbsConv_lt <|
          (abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast (show (1 : ℝ) < 1 + t k by linarith [ht_pos k]))
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum_all
      · apply div_nonneg
        · split_ifs
          · exact residueClass_nonneg a n
          · exact le_rfl
        · positivity
      · apply div_le_div_of_nonneg_right _ (by positivity)
        split_ifs
        · exact le_rfl
        · exact residueClass_nonneg a n
    have hswap : ∑ k ∈ Finset.range K,
        t k * (∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + t k)) =
        ∑' n : ℕ, ∑ k ∈ Finset.range K,
          t k * ((if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + t k)) := by
      simp_rw [← tsum_mul_left]
      exact (Summable.tsum_finsetSum hsumm_k).symm
    rw [hswap]
    have h2S : 2 * S = ∑' n : ℕ, 2 * (if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0) :=
      tsum_mul_left.symm
    rw [h2S]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_sum hsumm_k) (hS.mul_left 2)
    by_cases hnp : n.Prime ∧ (n : ZMod q) = a
    · rcases hnp with ⟨hp, hmod⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.pos
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have hres : residueClass a n = Real.log (n : ℝ) := by
        dsimp [residueClass]
        rw [Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod q) = a} from hmod),
          vonMangoldt_apply_prime hp]
      have hterm_eq : ∀ k : ℕ,
          t k * ((if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + t k)) =
            (n : ℝ)⁻¹ * (((2 : ℝ) ^ k * (Real.log (n : ℝ) / (2 : ℝ) ^ K)) *
              rexp (-((2 : ℝ) ^ k * (Real.log (n : ℝ) / (2 : ℝ) ^ K)))) := by
        intro k
        simp only [hp, ↓reduceIte, hres]
        have hrpow : (n : ℝ) ^ (1 + t k) = (n : ℝ) * rexp (t k * Real.log (n : ℝ)) := by
          rw [Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_def_of_pos hn_pos,
            mul_comm (Real.log (n : ℝ))]
        rw [hrpow]
        have harg : (2 : ℝ) ^ k * (Real.log (n : ℝ) / (2 : ℝ) ^ K) = t k * Real.log (n : ℝ) := by
          dsimp [t]; ring
        rw [harg, Real.exp_neg]
        field_simp [hn_pos.ne', (Real.exp_pos _).ne']
      simp_rw [hterm_eq, ← Finset.mul_sum]
      simp only [hp, hmod, and_self, ↓reduceIte]
      have hdyad := dyadic_mul_exp_neg_sum_le_two
        (u₀ := Real.log (n : ℝ) / (2 : ℝ) ^ K) (by positivity) K
      nlinarith [inv_nonneg.mpr hn_pos.le]
    · simp only [hnp, ↓reduceIte, mul_zero]
      apply Finset.sum_nonpos
      intro k _
      by_cases hp : n.Prime
      · have hmod : (n : ZMod q) ≠ a := fun h ↦ hnp ⟨hp, h⟩
        have hres0 : residueClass a n = 0 := by
          dsimp [residueClass]
          exact Set.indicator_of_notMem hmod _
        simp only [hp, ↓reduceIte, hres0, zero_div, mul_zero, le_rfl]
      · simp only [hp, ↓reduceIte, zero_div, mul_zero, le_rfl]
  -- Combine bounds to get contradiction with hK
  have hC_bound : (∑ k ∈ Finset.range K, t k) * C' ≤ |C'| := by
    have h1 : C' ≤ |C'| := le_abs_self C'
    have h2 : 0 ≤ ∑ k ∈ Finset.range K, t k := Finset.sum_nonneg fun k _ ↦ (ht_pos k).le
    calc (∑ k ∈ Finset.range K, t k) * C'
        ≤ (∑ k ∈ Finset.range K, t k) * |C'| := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ 1 * |C'| := mul_le_mul_of_nonneg_right ht_sum_le (abs_nonneg C')
      _ = |C'| := one_mul _
  have hB_bound : (∑ k ∈ Finset.range K, t k) * B ≤ B := by
    calc (∑ k ∈ Finset.range K, t k) * B ≤ 1 * B := mul_le_mul_of_nonneg_right ht_sum_le hB_nonneg
      _ = B := one_mul _
  have hfinal : (K : ℝ) * (q.totient : ℝ)⁻¹ ≤ |C'| + B + 2 * S := by linarith
  have hqtot_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hfinal2 : (K : ℝ) ≤ (|C'| + B + 2 * S) * (q.totient : ℝ) := by
    rwa [mul_inv_le_iff₀ hqtot_pos] at hfinal
  linarith

/-- For any `q ≠ 0`, unit `a : ZMod q`, threshold `Q : ℕ`, and `η > 0`, there is a finite set `P`
of primes `p ≥ Q` with `(p : ZMod q) = a` such that `∏ p ∈ P, (1 - 1/p) ≤ η`. -/
private lemma exists_finset_primes_mod_prod_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (Q : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Q ≤ p ∧ (p : ZMod q) = a) ∧
      ∏ p ∈ P, (1 - (p : ℝ)⁻¹) ≤ η := by
  let f : ℕ → ℝ := fun n ↦ if n.Prime ∧ Q ≤ n ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ by dsimp [f]; split_ifs <;> positivity
  have hf_not_summable : ¬ Summable f := by
    intro hf
    apply not_summable_prime_inv_mod ha
    let g : ℕ → ℝ := fun n ↦ if n.Prime ∧ n < Q ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0
    have hg : Summable g := by
      refine summable_of_ne_finset_zero (s := Finset.range Q) fun n hn ↦ ?_
      dsimp [g]
      have hge : Q ≤ n := by simpa [Finset.mem_range] using hn
      simp [Nat.not_lt.mpr hge]
    refine (hf.add hg).congr fun n ↦ ?_
    dsimp [f, g]
    by_cases hp : n.Prime ∧ (n : ZMod q) = a
    · by_cases hQ : Q ≤ n
      · have hnotlt : ¬ n < Q := Nat.not_lt.mpr hQ
        simp [hp.1, hp.2, hQ, hnotlt]
      · have hlt : n < Q := Nat.lt_of_not_ge hQ
        simp [hp.1, hp.2, hQ, hlt]
    · have h1 : ¬ (n.Prime ∧ Q ≤ n ∧ (n : ZMod q) = a) := fun h ↦ hp ⟨h.1, h.2.2⟩
      have h2 : ¬ (n.Prime ∧ n < Q ∧ (n : ZMod q) = a) := fun h ↦ hp ⟨h.1, h.2.2⟩
      simp [hp, h1, h2]
  -- Since f ≥ 0 and ¬ Summable f, there is a Finset S with ∑ n ∈ S, f n ≥ -log η
  have hunbdd : ∃ S : Finset ℕ, -Real.log η ≤ ∑ n ∈ S, f n := by
    by_contra h
    push Not at h
    exact hf_not_summable (summable_of_sum_le hf_nonneg fun S ↦ (h S).le)
  obtain ⟨S, hS⟩ := hunbdd
  let P : Finset ℕ := S.filter fun n ↦ n.Prime ∧ Q ≤ n ∧ (n : ZMod q) = a
  refine ⟨P, fun p hp ↦ (Finset.mem_filter.mp hp).2, ?_⟩
  have hsum_P : ∑ p ∈ P, (p : ℝ)⁻¹ = ∑ n ∈ S, f n := by
    rw [Finset.sum_filter]
  have hprod_le : ∏ p ∈ P, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ P, rexp (-(p : ℝ)⁻¹) := by
    clear hS hsum_P hf_not_summable hf_nonneg
    induction P using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 : 1 - (a : ℝ)⁻¹ ≤ rexp (-(a : ℝ)⁻¹) := by
        linarith [Real.add_one_le_exp (-(a : ℝ)⁻¹)]
      have hnonneg : 0 ≤ 1 - (a : ℝ)⁻¹ := by
        by_cases ha0 : a = 0
        · subst ha0; simp
        · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha0
          have : (a : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
          linarith
      have hprod_nonneg : 0 ≤ ∏ x ∈ s, (1 - (x : ℝ)⁻¹) := by
        apply Finset.prod_nonneg
        intro x _
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx0
          linarith [inv_le_one_of_one_le₀ hx1]
      exact mul_le_mul h1 ih hprod_nonneg (Real.exp_pos _).le
  calc ∏ p ∈ P, (1 - (p : ℝ)⁻¹)
      ≤ ∏ p ∈ P, rexp (-(p : ℝ)⁻¹) := hprod_le
    _ = rexp (∑ p ∈ P, -(p : ℝ)⁻¹) := (Real.exp_sum P _).symm
    _ = rexp (-(∑ p ∈ P, (p : ℝ)⁻¹)) := by rw [Finset.sum_neg_distrib]
    _ ≤ rexp (Real.log η) := by
        apply Real.exp_le_exp.mpr
        linarith [hS, hsum_P]
    _ = η := Real.exp_log hη

/-- For a finite set `P` of primes, `(∏ p ∈ P, p).totient = (∏ p ∈ P, p) * ∏ p ∈ P, (1 - 1/p)`. -/
private lemma totient_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((∏ p ∈ P, p).totient : ℝ) = (∏ p ∈ P, (p : ℝ)) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := hP a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact (Nat.coprime_primes ha_prime (hs_prime p hp)).mpr (fun h ↦ ha (h ▸ hp))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_prime,
      Nat.cast_mul, ih hs_prime, Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_prime.pos
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub ha_prime.one_lt.le, Nat.cast_one]
    rw [hcast]
    field_simp [ha_pos.ne']

/-- Periodic sieve bound: the number of `n ∈ [1, N]` divisible by no prime in `P` is at most
`N * ∏_{p ∈ P} (1 - 1/p) + ∏_{p ∈ P} p`. -/
private lemma card_not_dvd_finset_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (((Finset.Icc 1 N).filter fun n ↦ ∀ p ∈ P, ¬ p ∣ n).card : ℝ) ≤
      (N : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) + (∏ p ∈ P, p : ℕ) := by
  set R : ℕ := ∏ p ∈ P, p
  have hR_pos : 0 < R := Finset.prod_pos fun p hp ↦ (hP p hp).pos
  have hcop_iff : ∀ n : ℕ, (∀ p ∈ P, ¬ p ∣ n) ↔ n.Coprime R := by
    intro n
    constructor
    · intro h
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact ((hP p hp).coprime_iff_not_dvd.mpr (h p hp)).symm
    · intro h p hp hdvd
      have hpR : p ∣ R := Finset.dvd_prod_of_mem _ hp
      exact (hP p hp).not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hdvd hpR)
  -- Inject filtered set into range (N / R + 1) ×ˢ (range R).filter (R.Coprime ·)
  let S := (Finset.Icc 1 N).filter fun n ↦ ∀ p ∈ P, ¬ p ∣ n
  let T := Finset.range (N / R + 1) ×ˢ (Finset.range R).filter fun r ↦ R.Coprime r
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun n ↦ (n / R, n % R)) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2), Nat.mod_lt n hR_pos, ?_⟩
      have hcop : n.Coprime R := (hcop_iff n).mp hn.2
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
      exact hcop.symm
    · intro n₁ _ n₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rw [← Nat.div_add_mod n₁ R, ← Nat.div_add_mod n₂ R, heq.1, heq.2]
  have hT_card : T.card = (N / R + 1) * R.totient := by
    rw [Finset.card_product, Finset.card_range, Nat.totient_eq_card_coprime]
  have hcard_R : (S.card : ℝ) ≤ ((N / R : ℕ) : ℝ) * (R.totient : ℝ) + (R.totient : ℝ) := by
    have h1 : (S.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hcard
    rw [hT_card, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
    linarith
  have htot_le_R : (R.totient : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (Nat.totient_le R)
  have hdiv_le : ((N / R : ℕ) : ℝ) * (R : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N R
  have htot_eq : (R.totient : ℝ) = (R : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
    simpa [R, Nat.cast_prod] using totient_prod_primes P hP
  have hprod_nonneg : 0 ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).one_lt.le
    linarith [inv_le_one_of_one_le₀ hp1]
  calc (S.card : ℝ)
      ≤ ((N / R : ℕ) : ℝ) * (R.totient : ℝ) + (R.totient : ℝ) := hcard_R
    _ = (((N / R : ℕ) : ℝ) * (R : ℝ)) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) + (R.totient : ℝ) := by
        rw [htot_eq]; ring
    _ ≤ (N : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) + (R : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hdiv_le hprod_nonneg]

/-- Count of multiples of `d ≥ 1` in `[1, N]` is at most `N / d`. -/
private lemma card_multiples_Icc_le (d N : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter fun n ↦ d ∣ n).card ≤ N / d := by
  have hinj : ((Finset.Icc 1 N).filter fun n ↦ d ∣ n).card ≤ (Finset.Icc 1 (N / d)).card := by
    refine Finset.card_le_card_of_injOn (fun n ↦ n / d) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      rcases hn with ⟨⟨hn1, hnN⟩, hdvd⟩
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd, Nat.div_le_div_right hnN⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
  simpa using hinj

/-- Telescoping bound on reciprocals of squares: `∑ k ∈ Icc Q M, (k : ℝ)⁻² ≤ (Q - 1)⁻¹` for `Q ≥ 2`. -/
private lemma sum_inv_sq_Icc_le {Q M : ℕ} (hQ : 2 ≤ Q) :
    ∑ k ∈ Finset.Icc Q M, ((k : ℝ) ^ 2)⁻¹ ≤ ((Q : ℝ) - 1)⁻¹ := by
  by_cases hQM : M < Q
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      linarith
    positivity
  · have hterm : ∀ k ∈ Finset.Icc Q M,
        ((k : ℝ) ^ 2)⁻¹ ≤ ((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹ := by
      intro k hk
      have hkQ : Q ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hQ hkQ)
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      rw [inv_sub_inv hk1.ne' hk0.ne']
      have hnum : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
      rw [hnum, one_div]
      exact inv_anti₀ (mul_pos hk1 hk0) (by nlinarith)
    have hsum := Finset.sum_le_sum hterm
    have htele : ∑ k ∈ Finset.Icc Q M, (((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹) =
        ((Q : ℝ) - 1)⁻¹ - (M : ℝ)⁻¹ := by
      have hQM' : Q ≤ M := Nat.le_of_not_lt hQM
      clear hQM hterm hsum
      induction M, hQM' using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    rw [htele] at hsum
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
    linarith

/-- Square-prime union bound: for `Q ≥ 2` and `P` with all `p ∈ P` satisfying `Q ≤ p`,
the number of `n ∈ [1, N]` divisible by `p^2` for some `p ∈ P` is at most `N / (Q - 1)`. -/
private lemma card_dvd_sq_finset_le (P : Finset ℕ) {Q : ℕ} (hQ : 2 ≤ Q)
    (hPQ : ∀ p ∈ P, Q ≤ p) (N : ℕ) :
    (((Finset.Icc 1 N).filter fun n ↦ ∃ p ∈ P, p ^ 2 ∣ n).card : ℝ) ≤
      (N : ℝ) / ((Q : ℝ) - 1) := by
  have hsub : ((Finset.Icc 1 N).filter fun n ↦ ∃ p ∈ P, p ^ 2 ∣ n) ⊆
      P.biUnion (fun p ↦ (Finset.Icc 1 N).filter fun n ↦ p ^ 2 ∣ n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hn ⊢
    rcases hn.2 with ⟨p, hp, hdvd⟩
    exact ⟨p, hp, hn.1, hdvd⟩
  have hcard1 : (((Finset.Icc 1 N).filter fun n ↦ ∃ p ∈ P, p ^ 2 ∣ n).card : ℝ) ≤
      ∑ p ∈ P, (((Finset.Icc 1 N).filter fun n ↦ p ^ 2 ∣ n).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard2 : ∑ p ∈ P, (((Finset.Icc 1 N).filter fun n ↦ p ^ 2 ∣ n).card : ℝ) ≤
      ∑ p ∈ P, (N : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
    apply Finset.sum_le_sum
    intro p hp
    have hpQ : Q ≤ p := hPQ p hp
    have hp_pos : 0 < p := by omega
    have hp2_pos : 0 < p ^ 2 := by positivity
    have h1 : (((Finset.Icc 1 N).filter fun n ↦ p ^ 2 ∣ n).card : ℝ) ≤ ((N / p ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_multiples_Icc_le (p ^ 2) N hp2_pos)
    have h2 : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) ^ 2) := by
      have hpr_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N (p ^ 2)
    rw [div_eq_mul_inv] at h2
    exact h1.trans h2
  set M := P.sup id
  have hP_sub : P ⊆ Finset.Icc Q M := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨hPQ p hp, Finset.le_sup (f := id) hp⟩
  have hsum_P : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ((Q : ℝ) - 1)⁻¹ := by
    calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Icc Q M, ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity
      _ ≤ ((Q : ℝ) - 1)⁻¹ := sum_inv_sq_Icc_le hQ
  calc (((Finset.Icc 1 N).filter fun n ↦ ∃ p ∈ P, p ^ 2 ∣ n).card : ℝ)
      ≤ ∑ p ∈ P, (N : ℝ) * ((p : ℝ) ^ 2)⁻¹ := hcard1.trans hcard2
    _ = (N : ℝ) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * ((Q : ℝ) - 1)⁻¹ := mul_le_mul_of_nonneg_left hsum_P (Nat.cast_nonneg N)
    _ = (N : ℝ) / ((Q : ℝ) - 1) := (div_eq_mul_inv _ _).symm

/-- Normalized sum-of-divisors function `h(n) = σ(n) / n`. -/
private noncomputable def h (n : ℕ) : ℝ := (σ 1 n : ℝ) / (n : ℝ)

/-- Truncated reciprocal divisor sum `h_y(n) = ∑_{d ∣ n, d ≤ y} 1 / d`. -/
private noncomputable def hy (y n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ y), (d : ℝ)⁻¹

/-- For `n ≥ 1`, `h(n) = ∑_{d ∈ n.divisors} (d : ℝ)⁻¹`. -/
private lemma h_eq_sum_inv_divisors {n : ℕ} (hn : 0 < n) :
    h n = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
  unfold h
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_nbij (fun d ↦ n / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn.ne'⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.dvd_of_mem_divisors hd₁
    have h2 := Nat.dvd_of_mem_divisors hd₂
    have hmul : (n / d₁) * d₁ = (n / d₂) * d₂ := by
      rw [Nat.div_mul_cancel h1, Nat.div_mul_cancel h2]
    dsimp only at heq
    rw [heq] at hmul
    have hnd2_pos : 0 < n / d₂ := Nat.div_pos (Nat.le_of_dvd hn h2) (Nat.pos_of_mem_divisors hd₂)
    exact Nat.eq_of_mul_eq_mul_left hnd2_pos hmul
  · intro d hd
    refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn.ne'⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne'
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd_pos
    have hmul : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    field_simp [(Nat.cast_pos.mpr hn).ne', (Nat.cast_pos.mpr hnd_pos).ne']
    linarith

/-- For `n ≥ 1`, `hy y n ≤ h n`. -/
private lemma hy_le_h (y : ℕ) {n : ℕ} (hn : 0 < n) : hy y n ≤ h n := by
  rw [h_eq_sum_inv_divisors hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity

/-- Tail divisor sum `h(n) - hy(y, n) = ∑_{d ∣ n, y < d} 1/d`. -/
private lemma h_sub_hy_eq (y : ℕ) {n : ℕ} (hn : 0 < n) :
    h n - hy y n = ∑ d ∈ n.divisors.filter (y < ·), (d : ℝ)⁻¹ := by
  rw [h_eq_sum_inv_divisors hn, hy]
  have hpart : ∑ d ∈ n.divisors, (d : ℝ)⁻¹ =
      (∑ d ∈ n.divisors.filter (· ≤ y), (d : ℝ)⁻¹) +
      (∑ d ∈ n.divisors.filter (fun d ↦ ¬ d ≤ y), (d : ℝ)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hfilt : n.divisors.filter (fun d ↦ ¬ d ≤ y) = n.divisors.filter (y < ·) := by
    ext d; simp
  rw [hfilt] at hpart
  linarith

/-- Markov tail bound: for `y ≥ 1` and `δ > 0`,
`#{n ∈ [1, N] | δ ≤ h(n) - hy(y, n)} ≤ N / (δ * y)`. -/
private lemma card_tail_ge_le {y : ℕ} (hy_pos : 1 ≤ y) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (((Finset.Icc 1 N).filter fun n ↦ δ ≤ h n - hy y n).card : ℝ) ≤
      (N : ℝ) / (δ * (y : ℝ)) := by
  let S := (Finset.Icc 1 N).filter fun n ↦ δ ≤ h n - hy y n
  have hmarkov : δ * (S.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (h n - hy y n) := by
    calc δ * (S.card : ℝ)
        = ∑ _n ∈ S, δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ S, (h n - hy y n) := Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (h n - hy y n) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦ ?_
          exact sub_nonneg.mpr (hy_le_h y (Finset.mem_Icc.mp hn).1)
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (h n - hy y n) =
      ∑ d ∈ Finset.Icc (y + 1) N, (d : ℝ)⁻¹ * (((Finset.Icc 1 N).filter fun n ↦ d ∣ n).card : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (h n - hy y n) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc (y + 1) N, if d ∣ n then (d : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      rw [h_sub_hy_eq y hn1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hdy⟩
        exact ⟨⟨hdy, (Nat.le_of_dvd hn1 hdvd).trans hnN⟩, hdvd⟩
      · rintro ⟨⟨hdy, _⟩, hdvd⟩
        exact ⟨⟨hdvd, by omega⟩, hdy⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_le : ∑ n ∈ Finset.Icc 1 N, (h n - hy y n) ≤ (N : ℝ) / (y : ℝ) := by
    rw [hsum_eq]
    calc ∑ d ∈ Finset.Icc (y + 1) N, (d : ℝ)⁻¹ * (((Finset.Icc 1 N).filter fun n ↦ d ∣ n).card : ℝ)
        ≤ ∑ d ∈ Finset.Icc (y + 1) N, (d : ℝ)⁻¹ * ((N : ℝ) * (d : ℝ)⁻¹) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 : (((Finset.Icc 1 N).filter fun n ↦ d ∣ n).card : ℝ) ≤ ((N / d : ℕ) : ℝ) :=
            Nat.cast_le.mpr (card_multiples_Icc_le d N hd_pos)
          have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
            exact_mod_cast Nat.div_mul_le_self N d
          rw [div_eq_mul_inv] at h2
          exact h1.trans h2
      _ = (N : ℝ) * ∑ d ∈ Finset.Icc (y + 1) N, ((d : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          ring
      _ ≤ (N : ℝ) * (((y + 1 : ℕ) : ℝ) - 1)⁻¹ := by
          exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (by omega)) (Nat.cast_nonneg N)
      _ = (N : ℝ) / (y : ℝ) := by
          push_cast; rw [add_sub_cancel_right, div_eq_mul_inv]
  have hy_rpos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
  rw [le_div_iff₀ (mul_pos hδ hy_rpos)]
  have h2 := hmarkov.trans hsum_le
  rw [le_div_iff₀ hy_rpos] at h2
  linarith

/-- If prime `p` strictly divides `n` (`p ∣ n` and `¬ p^2 ∣ n`), then
`σ 1 n = (p + 1) * σ 1 (n / p)` and `h n = (1 + (p : ℝ)⁻¹) * h (n / p)`. -/
private lemma sigma_and_h_of_exact_prime_dvd {p n : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n) (hndvd2 : ¬ p ^ 2 ∣ n) :
    σ 1 n = (p + 1) * σ 1 (n / p) ∧ h n = (1 + (p : ℝ)⁻¹) * h (n / p) := by
  have hcop : Nat.Coprime p (n / p) := by
    refine hp.coprime_iff_not_dvd.mpr fun h ↦ hndvd2 ?_
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hn : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    rw [← hn, hk]; ring
  have hsig_p : σ 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_apply, hp.divisors]
    simp [Finset.sum_pair hp.ne_one.symm, add_comm]
  have hsig : σ 1 n = (p + 1) * σ 1 (n / p) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_p]
  refine ⟨hsig, ?_⟩
  unfold h
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    exact hndvd2 (hn0 ▸ dvd_zero _)
  have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hp.pos
  have hmul : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  rw [hsig, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hmul]
  field_simp [hp_pos.ne', (Nat.cast_pos.mpr hnp_pos).ne']

/-- Narrow-band bound: for a finite set `P` of primes with `∀ p ∈ P, Q ≤ p`, `Pmax = P.sup id + 1`,
and `δ = (Pmax * (Pmax + 1))⁻¹`, the number of `n ∈ [1, N]` having an exact prime divisor `p ∈ P`
and satisfying `2 ≤ h n ≤ 2 + δ` is at most `N / Q`. -/
private lemma card_band_with_exact_prime_le (P : Finset ℕ) {Q : ℕ} (hQ : 1 ≤ Q)
    (hP : ∀ p ∈ P, p.Prime ∧ Q ≤ p) (N : ℕ) :
    let Pmax : ℕ := P.sup id + 1
    let δ : ℝ := ((Pmax : ℝ) * ((Pmax : ℝ) + 1))⁻¹
    ((Finset.Icc 1 N).filter fun n ↦
        (2 ≤ h n ∧ h n ≤ 2 + δ) ∧ ∃ p ∈ P, p ∣ n ∧ ¬ p ^ 2 ∣ n).card ≤ N / Q := by
  intro Pmax δ
  let S := (Finset.Icc 1 N).filter fun n ↦
    (2 ≤ h n ∧ h n ≤ 2 + δ) ∧ ∃ p ∈ P, p ∣ n ∧ ¬ p ^ 2 ∣ n
  -- Choose for each n ∈ S a prime p(n) ∈ P with p(n) ∥ n
  have hex : ∀ n ∈ S, ∃ p ∈ P, p ∣ n ∧ ¬ p ^ 2 ∣ n := fun n hn ↦ (Finset.mem_filter.mp hn).2.2
  let chooseP : ℕ → ℕ := fun n ↦
    if h : ∃ p ∈ P, p ∣ n ∧ ¬ p ^ 2 ∣ n then Classical.choose h else 1
  have hchooseP : ∀ n ∈ S, chooseP n ∈ P ∧ chooseP n ∣ n ∧ ¬ (chooseP n) ^ 2 ∣ n := by
    intro n hn
    have h := hex n hn
    simp only [chooseP, h, ↓reduceDIte]
    exact Classical.choose_spec h
  -- Map n ↦ n / chooseP n into Icc 1 (N / Q)
  have hinj : S.card ≤ (Finset.Icc 1 (N / Q)).card := by
    refine Finset.card_le_card_of_injOn (fun n ↦ n / chooseP n) ?_ ?_
    · intro n hn
      rcases hchooseP n hn with ⟨hpP, hdvd, hndvd2⟩
      rcases hP (chooseP n) hpP with ⟨hpr, hpQ⟩
      have hn_mem := (Finset.mem_filter.mp hn).1
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hpr.pos, ?_⟩
      exact (Nat.div_le_div_left hpQ hQ).trans (Nat.div_le_div_right hnN)
    · intro n₁ hn₁ n₂ hn₂ heq
      set p₁ := chooseP n₁
      set p₂ := chooseP n₂
      rcases hchooseP n₁ hn₁ with ⟨hp₁P, hdvd₁, hndvd₁⟩
      rcases hchooseP n₂ hn₂ with ⟨hp₂P, hdvd₂, hndvd₂⟩
      have hp₁_prime := (hP p₁ hp₁P).1
      have hp₂_prime := (hP p₂ hp₂P).1
      have hband₁ := (Finset.mem_filter.mp hn₁).2.1
      have hband₂ := (Finset.mem_filter.mp hn₂).2.1
      have hh₁ := (sigma_and_h_of_exact_prime_dvd hp₁_prime hdvd₁ hndvd₁).2
      have hh₂ := (sigma_and_h_of_exact_prime_dvd hp₂_prime hdvd₂ hndvd₂).2
      -- Prove p₁ = p₂ by ruling out p₁ < p₂ and p₂ < p₁
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        have hgap : ∀ a b : ℕ, a ∈ P → b ∈ P → a < b →
            ¬ (2 ≤ (1 + (a : ℝ)⁻¹) * h (n₁ / p₁) ∧ (1 + (a : ℝ)⁻¹) * h (n₁ / p₁) ≤ 2 + δ ∧
               2 ≤ (1 + (b : ℝ)⁻¹) * h (n₁ / p₁) ∧ (1 + (b : ℝ)⁻¹) * h (n₁ / p₁) ≤ 2 + δ) := by
          intro a b haP hbP hab ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (hP a haP).1.pos
          have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (hP b hbP).1.pos
          have ha_le : (a : ℝ) ≤ (Pmax : ℝ) := by
            have : a ≤ P.sup id := Finset.le_sup (f := id) haP
            exact_mod_cast Nat.le_succ_of_le this
          have hb_le : (b : ℝ) ≤ (Pmax : ℝ) := by
            have : b ≤ P.sup id := Finset.le_sup (f := id) hbP
            exact_mod_cast Nat.le_succ_of_le this
          have hPmax_pos : (0 : ℝ) < (Pmax : ℝ) := by positivity
          have hab1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
            have : a + 1 ≤ b := hab
            have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
            linarith
          -- Ratio bound: (1 + 1/a) / (1 + 1/b) ≤ (2 + δ) / 2
          have hm_pos : 0 < h (n₁ / p₁) := by
            have h1b_pos : (0 : ℝ) < 1 + (b : ℝ)⁻¹ := by positivity
            nlinarith
          have hratio_le : (1 + (a : ℝ)⁻¹) / (1 + (b : ℝ)⁻¹) ≤ (2 + δ) / 2 := by
            have h1b_pos : (0 : ℝ) < 1 + (b : ℝ)⁻¹ := by positivity
            rw [div_le_div_iff₀ h1b_pos (by norm_num)]
            have : (1 + (a : ℝ)⁻¹) * h (n₁ / p₁) * 2 ≤ (2 + δ) * ((1 + (b : ℝ)⁻¹) * h (n₁ / p₁)) := by
              nlinarith
            nlinarith
          -- Lower bound on (1 + 1/a) / (1 + 1/b) - 1 = (b - a) / (a * (b + 1)) ≥ δ
          have hratio_ge : 1 + δ ≤ (1 + (a : ℝ)⁻¹) / (1 + (b : ℝ)⁻¹) := by
            have h1b_pos : (0 : ℝ) < 1 + (b : ℝ)⁻¹ := by positivity
            have hdiff : (1 + (a : ℝ)⁻¹) / (1 + (b : ℝ)⁻¹) - 1 =
                ((b : ℝ) - (a : ℝ)) / ((a : ℝ) * ((b : ℝ) + 1)) := by
              field_simp [ha_pos.ne', hb_pos.ne', h1b_pos.ne']
              ring
            have hden_le : (a : ℝ) * ((b : ℝ) + 1) ≤ (Pmax : ℝ) * ((Pmax : ℝ) + 1) := by
              nlinarith
            have hfrac_ge : δ ≤ ((b : ℝ) - (a : ℝ)) / ((a : ℝ) * ((b : ℝ) + 1)) := by
              dsimp [δ]
              rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have hprod_le : 1 * ((a : ℝ) * ((b : ℝ) + 1)) ≤
                  ((b : ℝ) - (a : ℝ)) * ((Pmax : ℝ) * ((Pmax : ℝ) + 1)) :=
                mul_le_mul hab1 hden_le (by positivity) (by linarith)
              linarith
            linarith
          have hδ_pos : 0 < δ := by dsimp [δ]; positivity
          linarith
        have hquot_eq : n₁ / p₁ = n₂ / p₂ := heq
        have hh₂' : h n₂ = (1 + (p₂ : ℝ)⁻¹) * h (n₁ / p₁) := hquot_eq ▸ hh₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hgap p₁ p₂ hp₁P hp₂P hlt ⟨hh₁ ▸ hband₁.1, hh₁ ▸ hband₁.2,
            hh₂' ▸ hband₂.1, hh₂' ▸ hband₂.2⟩
        · exact hgap p₂ p₁ hp₂P hp₁P hgt ⟨hh₂' ▸ hband₂.1, hh₂' ▸ hband₂.2,
            hh₁ ▸ hband₁.1, hh₁ ▸ hband₁.2⟩
      have hquot_eq : n₁ / p₁ = n₂ / p₂ := heq
      have hmul₁ : p₁ * (n₁ / p₁) = n₁ := Nat.mul_div_cancel' hdvd₁
      have hmul₂ : p₂ * (n₂ / p₂) = n₂ := Nat.mul_div_cancel' hdvd₂
      rw [← hmul₁, ← hmul₂, hquot_eq, hp_eq]
  simpa using hinj

end Helpers

/--
We say that $a,b\in \mathbb{N}$ are an amicable pair if $\sigma(a)=\sigma(b)=a+b$.
If $A(x)$ counts the number of amicable $1\leq a\leq b\leq x$ then one can show that $A(x) = o(x)$.
-/
theorem erdos_830.variants.erdos : A =o[atTop] id := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  -- Step 1: Choose Q ≥ 2 with 1/Q ≤ ε/10 and 1/(Q - 1) ≤ ε/10
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (10 / ε + 2)
  set Q : ℕ := max 2 Q₀
  have hQ2 : 2 ≤ Q := le_max_left 2 Q₀
  have hQ1 : 1 ≤ Q := by omega
  have hQ_gt : 10 / ε + 2 < (Q : ℝ) := lt_of_lt_of_le hQ₀ (Nat.cast_le.mpr (le_max_right 2 Q₀))
  have hinv_Qm1 : ((Q : ℝ) - 1)⁻¹ ≤ ε / 10 := by
    have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
      linarith
    rw [inv_le_iff_one_le_mul₀' hQm1_pos]
    have : 10 / ε < (Q : ℝ) - 1 := by linarith
    have := mul_lt_mul_of_pos_left this hε
    rw [mul_div_cancel₀ _ hε.ne'] at this
    linarith
  have hinv_Q : (Q : ℝ)⁻¹ ≤ ε / 10 := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
      linarith
    exact (inv_anti₀ hQm1_pos (by linarith)).trans hinv_Qm1
  -- Step 2: Choose finite set P₁ of primes ≥ Q with ∏ (1 - 1/p) ≤ ε/10
  obtain ⟨P₁, hP₁_spec, hP₁_prod⟩ :=
    exists_finset_primes_mod_prod_le (q := 1) (a := (1 : ZMod 1)) isUnit_one Q (by positivity : 0 < ε / 10)
  set Pmax : ℕ := P₁.sup id + 1
  set δ : ℝ := ((Pmax : ℝ) * ((Pmax : ℝ) + 1))⁻¹
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  -- Step 3: Choose y ≥ 1 with 1 / (δ * y) ≤ ε/10, and let M = lcm(1..y)
  obtain ⟨y₀, hy₀⟩ := exists_nat_gt (10 / (ε * δ))
  set y : ℕ := max 1 y₀
  have hy1 : 1 ≤ y := le_max_left 1 y₀
  have hy_bound : (δ * (y : ℝ))⁻¹ ≤ ε / 10 := by
    have hy_gt : 10 / (ε * δ) < (y : ℝ) := lt_of_lt_of_le hy₀ (Nat.cast_le.mpr (le_max_right 1 y₀))
    have hdy_pos : 0 < δ * (y : ℝ) := by positivity
    rw [inv_le_iff_one_le_mul₀' hdy_pos]
    have h1 := mul_lt_mul_of_pos_left hy_gt (mul_pos hε hδ_pos)
    rw [mul_div_cancel₀ _ (mul_pos hε hδ_pos).ne'] at h1
    linarith
  set M : ℕ := (Finset.Icc 1 y).lcm id
  have hM_pos : 0 < M := by
    have h1M : 1 ∣ M := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨le_rfl, hy1⟩)
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    have : ∃ d ∈ Finset.Icc 1 y, id d = 0 := Finset.lcm_eq_zero_iff.mp hM0
    rcases this with ⟨d, hd, hd0⟩
    have := (Finset.mem_Icc.mp hd).1
    dsimp [id] at hd0
    omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  -- Step 4: Choose finite set P₂ of primes ≥ Q with p ≡ -1 (mod M) and ∏ (1 - 1/p) ≤ ε/10
  obtain ⟨P₂, hP₂_spec, hP₂_prod⟩ :=
    exists_finset_primes_mod_prod_le (q := M) (a := (-1 : ZMod M)) isUnit_one.neg Q
      (by positivity : 0 < ε / 10)
  set R₁ : ℕ := ∏ p ∈ P₁, p
  set R₂ : ℕ := ∏ p ∈ P₂, p
  -- Step 5: Choose X₀ so that (R₁ + R₂) / X₀ ≤ 4 * ε / 10
  set X₀ : ℝ := max 1 (((R₁ : ℝ) + (R₂ : ℝ)) / (4 * ε / 10) + 1)
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  classical
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), id_eq, Real.norm_of_nonneg hx_pos.le]
  set N : ℕ := ⌊x⌋₊
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  -- Project amicable pairs (a, b) with 1 ≤ a ≤ b ≤ N injectively to their first coordinate a
  let S_amic := (Finset.Icc 1 N).filter fun a ↦ ∃ b ∈ Finset.Icc 1 N, a ≤ b ∧ IsAmicable a b
  have hA_le_S : A x ≤ (S_amic.card : ℝ) := by
    unfold A
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1) ?_ ?_)
    · intro p hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
      simp only [Finset.mem_coe, S_amic, Finset.mem_filter]
      exact ⟨hab.1.1, p.2, hab.1.2, hab.2⟩
    · intro p₁ h₁ p₂ h₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      have hb : p₁.2 = p₂.2 := by
        have hl₁ := h₁.2.2.left
        have hl₂ := h₂.2.2.left
        rw [heq] at hl₁
        omega
      exact Prod.ext heq hb
  -- Define the three covering bad sets for a ∈ S_amic
  let S_noM := (Finset.Icc 1 N).filter fun a ↦ ¬ M ∣ σ 1 a
  let S_tail := (Finset.Icc 1 N).filter fun a ↦ δ ≤ h a - hy y a
  let S_band := (Finset.Icc 1 N).filter fun a ↦ 2 ≤ h a ∧ h a ≤ 2 + δ
  have hcover : S_amic ⊆ S_noM ∪ S_tail ∪ S_band := by
    intro a ha
    simp only [S_amic, Finset.mem_filter] at ha
    rcases ha with ⟨haIcc, b, hbIcc, hab_le, ham⟩
    have ha_pos : 0 < a := (Finset.mem_Icc.mp haIcc).1
    have hb_pos : 0 < b := (Finset.mem_Icc.mp hbIcc).1
    have hab_lt : a < b := lt_of_le_of_ne hab_le ham.ne
    -- h a > 2 and h b < 2
    have hha_gt : 2 < h a := by
      unfold h
      rw [lt_div_iff₀ (Nat.cast_pos.mpr ha_pos), ham.left]
      have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab_lt
      push_cast; linarith
    have hhb_lt : h b < 2 := by
      unfold h
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hb_pos), ham.right]
      have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab_lt
      push_cast; linarith
    by_cases hM : M ∣ σ 1 a
    · -- Since M ∣ σ(a) = a + b, a and b share all divisors d ≤ y
      have hhy_eq : hy y a = hy y b := by
        unfold hy
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hda, _⟩, hdy⟩
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hda ha_pos
          have hdM : d ∣ M := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd1, hdy⟩)
          have hdsig : d ∣ a + b := ham.left ▸ hdM.trans hM
          exact ⟨⟨(Nat.dvd_add_right hda).mp hdsig, hb_pos.ne'⟩, hdy⟩
        · rintro ⟨⟨hdb, _⟩, hdy⟩
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdb hb_pos
          have hdM : d ∣ M := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd1, hdy⟩)
          have hdsig : d ∣ a + b := ham.left ▸ hdM.trans hM
          exact ⟨⟨(Nat.dvd_add_left hdb).mp hdsig, ha_pos.ne'⟩, hdy⟩
      have hhy_lt : hy y a < 2 := by
        calc hy y a = hy y b := hhy_eq
          _ ≤ h b := hy_le_h y hb_pos
          _ < 2 := hhb_lt
      by_cases htail : δ ≤ h a - hy y a
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haIcc, htail⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haIcc, hha_gt.le, ?_⟩)
        linarith
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haIcc, hM⟩))
  -- Bound |S_noM| ≤ (2ε/10) * N + R₂
  have hS_noM_le : (S_noM.card : ℝ) ≤ (2 * ε / 10) * (N : ℝ) + (R₂ : ℝ) := by
    let B₁ := (Finset.Icc 1 N).filter fun n ↦ ∀ p ∈ P₂, ¬ p ∣ n
    let B₂ := (Finset.Icc 1 N).filter fun n ↦ ∃ p ∈ P₂, p ^ 2 ∣ n
    have hsub : S_noM ⊆ B₁ ∪ B₂ := by
      intro n hn
      simp only [S_noM, Finset.mem_filter] at hn
      by_cases hex : ∃ p ∈ P₂, p ∣ n
      · rcases hex with ⟨p, hpP₂, hdvd⟩
        by_cases hdvd2 : p ^ 2 ∣ n
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, p, hpP₂, hdvd2⟩)
        · exfalso
          rcases hP₂_spec p hpP₂ with ⟨hpr, _, hmod⟩
          have hsig := (sigma_and_h_of_exact_prime_dvd hpr hdvd hdvd2).1
          have hMp1 : M ∣ p + 1 := by
            rw [← ZMod.natCast_eq_zero_iff]
            push_cast
            rw [hmod]
            ring
          exact hn.2 (hsig ▸ dvd_mul_of_dvd_left hMp1 _)
      · push Not at hex
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, hex⟩)
    have h1 : (S_noM.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B₁ B₂)
    have hB₁ : (B₁.card : ℝ) ≤ (N : ℝ) * (ε / 10) + (R₂ : ℝ) := by
      calc (B₁.card : ℝ)
          ≤ (N : ℝ) * ∏ p ∈ P₂, (1 - (p : ℝ)⁻¹) + (R₂ : ℝ) :=
            card_not_dvd_finset_primes P₂ (fun p hp ↦ (hP₂_spec p hp).1) N
        _ ≤ (N : ℝ) * (ε / 10) + (R₂ : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hP₂_prod (Nat.cast_nonneg N)]
    have hB₂ : (B₂.card : ℝ) ≤ (N : ℝ) * (ε / 10) := by
      calc (B₂.card : ℝ)
          ≤ (N : ℝ) / ((Q : ℝ) - 1) :=
            card_dvd_sq_finset_le P₂ hQ2 (fun p hp ↦ (hP₂_spec p hp).2.1) N
        _ = (N : ℝ) * ((Q : ℝ) - 1)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (N : ℝ) * (ε / 10) := mul_le_mul_of_nonneg_left hinv_Qm1 (Nat.cast_nonneg N)
    linarith
  -- Bound |S_tail| ≤ (ε/10) * N
  have hS_tail_le : (S_tail.card : ℝ) ≤ (ε / 10) * (N : ℝ) := by
    calc (S_tail.card : ℝ)
        ≤ (N : ℝ) / (δ * (y : ℝ)) := card_tail_ge_le hy1 hδ_pos N
      _ = (N : ℝ) * (δ * (y : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (N : ℝ) * (ε / 10) := mul_le_mul_of_nonneg_left hy_bound (Nat.cast_nonneg N)
      _ = (ε / 10) * (N : ℝ) := mul_comm _ _
  -- Bound |S_band| ≤ (3ε/10) * N + R₁
  have hS_band_le : (S_band.card : ℝ) ≤ (3 * ε / 10) * (N : ℝ) + (R₁ : ℝ) := by
    let C₁ := (Finset.Icc 1 N).filter fun n ↦ ∀ p ∈ P₁, ¬ p ∣ n
    let C₂ := (Finset.Icc 1 N).filter fun n ↦ ∃ p ∈ P₁, p ^ 2 ∣ n
    let C₃ := (Finset.Icc 1 N).filter fun n ↦
      (2 ≤ h n ∧ h n ≤ 2 + δ) ∧ ∃ p ∈ P₁, p ∣ n ∧ ¬ p ^ 2 ∣ n
    have hsub : S_band ⊆ C₁ ∪ C₂ ∪ C₃ := by
      intro n hn
      simp only [S_band, Finset.mem_filter] at hn
      by_cases hex : ∃ p ∈ P₁, p ∣ n
      · rcases hex with ⟨p, hpP₁, hdvd⟩
        by_cases hdvd2 : p ^ 2 ∣ n
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, p, hpP₁, hdvd2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, hn.2, p, hpP₁, hdvd, hdvd2⟩)
      · push Not at hex
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, hex⟩))
    have h1 : (S_band.card : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) + (C₃.card : ℝ) := by
      have hu1 := (Finset.card_le_card hsub).trans (Finset.card_union_le (C₁ ∪ C₂) C₃)
      have hu2 := Finset.card_union_le C₁ C₂
      have : S_band.card ≤ C₁.card + C₂.card + C₃.card := by omega
      exact_mod_cast this
    have hC₁ : (C₁.card : ℝ) ≤ (N : ℝ) * (ε / 10) + (R₁ : ℝ) := by
      calc (C₁.card : ℝ)
          ≤ (N : ℝ) * ∏ p ∈ P₁, (1 - (p : ℝ)⁻¹) + (R₁ : ℝ) :=
            card_not_dvd_finset_primes P₁ (fun p hp ↦ (hP₁_spec p hp).1) N
        _ ≤ (N : ℝ) * (ε / 10) + (R₁ : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hP₁_prod (Nat.cast_nonneg N)]
    have hC₂ : (C₂.card : ℝ) ≤ (N : ℝ) * (ε / 10) := by
      calc (C₂.card : ℝ)
          ≤ (N : ℝ) / ((Q : ℝ) - 1) :=
            card_dvd_sq_finset_le P₁ hQ2 (fun p hp ↦ (hP₁_spec p hp).2.1) N
        _ = (N : ℝ) * ((Q : ℝ) - 1)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (N : ℝ) * (ε / 10) := mul_le_mul_of_nonneg_left hinv_Qm1 (Nat.cast_nonneg N)
    have hC₃ : (C₃.card : ℝ) ≤ (N : ℝ) * (ε / 10) := by
      have hcard := card_band_with_exact_prime_le P₁ hQ1 (fun p hp ↦ ⟨(hP₁_spec p hp).1, (hP₁_spec p hp).2.1⟩) N
      have h1 : (C₃.card : ℝ) ≤ ((N / Q : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      have h2 : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hQ1)]
        exact_mod_cast Nat.div_mul_le_self N Q
      rw [div_eq_mul_inv] at h2
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hinv_Q (Nat.cast_nonneg N))
    linarith
  -- Combine all bounds
  have hS_total : (S_amic.card : ℝ) ≤ (S_noM.card : ℝ) + (S_tail.card : ℝ) + (S_band.card : ℝ) := by
    have hu1 := (Finset.card_le_card hcover).trans (Finset.card_union_le (S_noM ∪ S_tail) S_band)
    have hu2 := Finset.card_union_le S_noM S_tail
    have : S_amic.card ≤ S_noM.card + S_tail.card + S_band.card := by omega
    exact_mod_cast this
  have hR_bound : (R₁ : ℝ) + (R₂ : ℝ) ≤ (4 * ε / 10) * x := by
    have hx_gt : ((R₁ : ℝ) + (R₂ : ℝ)) / (4 * ε / 10) ≤ x := by
      have : ((R₁ : ℝ) + (R₂ : ℝ)) / (4 * ε / 10) + 1 ≤ x := (le_max_right _ _).trans hx
      linarith
    have hmul := (div_le_iff₀ (show (0 : ℝ) < 4 * ε / 10 by positivity)).mp hx_gt
    linarith
  have h6 : (6 * ε / 10) * (N : ℝ) ≤ (6 * ε / 10) * x :=
    mul_le_mul_of_nonneg_left hN_le (by positivity)
  linarith

end Erdos830
