/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Johan S. Pattung.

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Solution: Primality of OEIS A363102 for $n \ge 3$

Complete Lean 4 proof of `OeisA363102.a_eq_one_or_prime` declared in `Challenge.lean`.

Proof summary:
- For `n = 3`, `a 3 = 7` is prime.
- For `n = k + 4` (`k : ℕ`), write `m = (k + 4)^2 - 2`, `b = 2 * a051403 (k + 1) + (k + 4) * a051403 k`,
  `g = Nat.gcd m b`, and `a (k + 4) = m / g`.
- Modular checks modulo `3`, `5`, and `4` exclude `2`, `3`, and `5` as divisors of `a (k + 4)`, so
  any proper prime factor `q = (a (k + 4)).minFac` satisfies `7 ≤ q`.
- From `q ∣ m = (k + 4)^2 - 2`, one checks `q ≤ k + 1` (ruling out `q = k + 2, k + 3` directly).
- Using `2 * b = m * s + 2 * (k + 3) * (k + 1)!` (`s = ∑ i ∈ range (k + 1), i!`) and `q^i ∣ (k + 1)!`
  for `i * q ≤ k + 1`, induction shows `q^l ∣ g` for `l = (k + 1) / q ≥ 1`.
- If `a (k + 4)` were composite, then `q * q ≤ q * t = a (k + 4)` with `7 ≤ t`, giving
  `7 * q^(l + 1) ≤ m < (k + 4)^2 ≤ ((l + 1) * q + 2)^2`, contradicting `((j + 2) * q + 2)^2 < 7 * q^(j + 2)`
  for `q ≥ 7` and all `j ≥ 0`.
-/

@[expose] public section

namespace OeisA363102

section

open Nat Finset

/--
Auxiliary sequence A051403, defined as
$$\frac{(n+2) \sum_{k=0}^n k!}{2}$$
-/
def a051403 (n : ℕ) : ℕ :=
  let fact_sum := Finset.sum (range (n + 1)) (fun k => k.factorial)
  ((n + 2) * fact_sum) / 2

/--
Denominator of the continued fraction $1/(2-3/(3-4/(4-5/(...(n-1)-n/(-2)))))$.
The sequence is defined by the formula:
$$a(n) = \frac{n^2 - 2}{\gcd(n^2 - 2, 2 \cdot A051403(n-3) + n \cdot A051403(n-4))}$$
The formula is valid for $n \ge 3$.
-/
def a (n : ℕ) : ℕ :=
  let num : ℕ := n ^ 2 - 2
  let a051403_nm3 := a051403 (n - 3)
  let a051403_nm4 := a051403 (n - 4)
  let denom_arg := 2 * a051403_nm3 + n * a051403_nm4
  -- The subtraction n^2 - 2 is safe for n >= 3.
  num / Nat.gcd num denom_arg

end

private lemma term_pos (n : ℕ) (hn : 3 ≤ n) : 0 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  rw [a]
  have hs : 2 < (k + 3) ^ 2 := by
    nlinarith [Nat.zero_le (k * k)]
  have ha : 0 < (k + 3) ^ 2 - 2 := by omega
  generalize 2 * a051403 (k + 3 - 3) + (k + 3) * a051403 (k + 3 - 4) = b
  apply Nat.div_pos
  · exact Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)
  · have h := Nat.gcd_dvd_left ((k + 3) ^ 2 - 2) b
    by_contra! hz
    have he : Nat.gcd ((k + 3) ^ 2 - 2) b = 0 := by omega
    rw [he] at h
    obtain ⟨c, hc⟩ := h
    rw [Nat.zero_mul] at hc
    exact (Nat.ne_of_gt ha) hc

private lemma no_small_prime_divisor (n p : ℕ) (hn : 3 ≤ n) (hp : Nat.Prime p)
    (hlt : p < a n) : ¬ p ∣ a n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  cases k with
  | zero =>
    have ha : a (0 + 3) = 7 := by decide
    rw [ha] at hlt ⊢
    have hp2 := hp.two_le
    interval_cases p <;> decide
  | succ k =>
    have hx (j : ℕ) : 2 * a051403 j =
        (j + 2) * (∑ i ∈ Finset.range (j + 1), i.factorial) := by
      unfold a051403
      dsimp only
      let s := ∑ i ∈ Finset.range (j + 1), i.factorial
      change 2 * (((j + 2) * s) / 2) = (j + 2) * s
      have hs (t : ℕ) : 2 ∣ ∑ i ∈ Finset.range (t + 2), i.factorial := by
        induction t with
        | zero => decide
        | succ t ih =>
          rw [show t + 1 + 2 = (t + 2) + 1 by omega, Finset.sum_range_succ]
          exact dvd_add ih (Nat.dvd_factorial (by decide) (by omega))
      have hd : 2 ∣ (j + 2) * s := by
        cases j with
        | zero => exact dvd_mul_right 2 s
        | succ t => exact dvd_mul_of_dvd_right (hs t) _
      simpa [Nat.mul_comm] using Nat.div_mul_cancel hd
    let s := ∑ i ∈ Finset.range (k + 1), i.factorial
    let b := 2 * a051403 (k + 1) + (k + 4) * a051403 k
    let m := (k + 4) ^ 2 - 2
    have hm : m + 2 = (k + 4) ^ 2 := by
      dsimp [m]
      have : 2 ≤ (k + 4) ^ 2 := by nlinarith [Nat.zero_le (k * k)]
      omega
    have hb : 2 * b = m * s + 2 * (k + 3) * (k + 1).factorial := by
      have h1 := hx (k + 1)
      have h0 := hx k
      rw [Finset.sum_range_succ] at h1
      change 2 * a051403 (k + 1) = (k + 1 + 2) * (s + (k + 1).factorial) at h1
      change 2 * a051403 k = (k + 2) * s at h0
      calc
        2 * b = 2 * (2 * a051403 (k + 1)) + (k + 4) * (2 * a051403 k) := by dsimp [b]; ring
        _ = m * s + 2 * (k + 3) * (k + 1).factorial := by
          rw [h1, h0]
          nlinarith only [congrArg (fun z : ℕ => z * s) hm]
    have ha : a (k + 1 + 3) = m / Nat.gcd m b := by
      rw [a]
      dsimp only [m, b]
      rw [show k + 1 + 3 - 3 = k + 1 by omega, show k + 1 + 3 - 4 = k by omega, show k + 1 + 3 = k + 4 by omega]
    rw [ha] at hlt ⊢
    intro hd
    let g := Nat.gcd m b
    let a := m / g
    change p < a at hlt
    change p ∣ a at hd
    have he : a * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m b)
    have hgpos : 0 < g := by
      have hs : 2 < (k + 4) ^ 2 := by nlinarith [Nat.zero_le (k * k)]
      have hmpos : 0 < m := by omega
      by_contra! h
      have hz : g = 0 := by omega
      simp [hz] at he
      omega
    have hsqmod (d : ℕ) : ((m + 2) % d) = ((k + 4) % d * ((k + 4) % d)) % d := by
      rw [hm, pow_two, Nat.mul_mod]
    have hm3 : ¬ 3 ∣ m := by
      intro h
      have hz := Nat.mod_eq_zero_of_dvd h
      have hh := hsqmod 3
      have hr := Nat.mod_lt (k + 4) (by decide : 0 < 3)
      generalize (k + 4) % 3 = r at hh hr
      interval_cases r <;> norm_num at hh <;> omega
    have hm5 : ¬ 5 ∣ m := by
      intro h
      have hz := Nat.mod_eq_zero_of_dvd h
      have hh := hsqmod 5
      have hr := Nat.mod_lt (k + 4) (by decide : 0 < 5)
      generalize (k + 4) % 5 = r at hh hr
      interval_cases r <;> norm_num at hh <;> omega
    have ha2 : ¬ 2 ∣ a := by
      intro h
      have h2m : 2 ∣ m := he ▸ dvd_mul_of_dvd_left h g
      have hz := Nat.mod_eq_zero_of_dvd h2m
      have hh := hsqmod 2
      have hn2 : 2 ∣ k + 4 := by
        apply Nat.dvd_of_mod_eq_zero
        by_contra! hc
        have hr1 : (k + 4) % 2 = 1 := by omega
        rw [hr1] at hh
        norm_num at hh
        omega
      have h2b : 2 ∣ b := dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_left hn2 _)
      obtain ⟨u, hu⟩ := h
      obtain ⟨v, hv⟩ := Nat.dvd_gcd h2m h2b
      have hv' : g = 2 * v := hv
      have h4m : 4 ∣ m := ⟨u * v, by rw [← he, hu, hv']; ring⟩
      have h4z := Nat.mod_eq_zero_of_dvd h4m
      have hh4 := hsqmod 4
      have hr4 := Nat.mod_lt (k + 4) (by decide : 0 < 4)
      generalize (k + 4) % 4 = r at hh4 hr4
      interval_cases r <;> norm_num at hh4 <;> omega
    have hlarge (d : ℕ) (hd1 : 1 < d) (hda : d ∣ a) : 7 ≤ d := by
      have hdm : d ∣ m := he ▸ dvd_mul_of_dvd_left hda g
      by_contra! hh
      interval_cases d
      · exact ha2 hda
      · exact hm3 hdm
      · exact ha2 (dvd_trans (by decide : 2 ∣ 4) hda)
      · exact hm5 hdm
      · exact ha2 (dvd_trans (by decide : 2 ∣ 6) hda)
    let q := a.minFac
    have ha1 : 1 < a := by have := hp.two_le; omega
    have hq : Nat.Prime q := Nat.minFac_prime (by omega : a ≠ 1)
    have hqa : q ∣ a := Nat.minFac_dvd a
    have hqp : q ≤ p := by
      change a.minFac ≤ p
      have := hp.two_le
      exact Nat.minFac_le_of_dvd (by omega) hd
    obtain ⟨t, ht⟩ := hqa
    have ht1 : 1 < t := by
      by_contra! hh
      have hc : t = 0 ∨ t = 1 := by omega
      rcases hc with hc | hc
      · rw [hc, Nat.mul_zero] at ht
        omega
      · rw [hc, Nat.mul_one] at ht
        omega
    have hta : t ∣ a := ht ▸ dvd_mul_left t q
    have ht7 := hlarge t ht1 hta
    have hq7 := hlarge q (by have := hq.two_le; omega) ⟨t, ht⟩
    have hqt : q ≤ t := Nat.minFac_le_of_dvd (by omega) hta
    have hqm : q ∣ m := he ▸ dvd_mul_of_dvd_left (show q ∣ a from ⟨t, ht⟩) g
    have hqle : q ≤ k + 1 := by
      have hqs : q * q ≤ m := calc
        q * q ≤ q * t := Nat.mul_le_mul_left _ hqt
        _ = a := ht.symm
        _ ≤ m := by rw [← he]; simpa using Nat.mul_le_mul_left a (show 1 ≤ g by omega)
      have hqn : q < k + 4 := by
        by_contra! hh
        have hh' := Nat.mul_le_mul hh hh
        nlinarith only [hh', hqs, hm]
      by_contra! hh
      have hcases : q = k + 2 ∨ q = k + 3 := by omega
      rcases hcases with hcase | hcase
      · have h₁ : m = q * (q + 4) + 2 := by
          have hh' : k + 4 = q + 2 := by omega
          rw [hh'] at hm
          nlinarith only [hm]
        rw [h₁] at hqm
        have h₂ : q ∣ 2 := (Nat.dvd_add_iff_right (dvd_mul_right q (q + 4))).2 hqm
        have := Nat.le_of_dvd (by decide : 0 < 2) h₂
        omega
      · have h₁ : m + 1 = q * (q + 2) := by
          have hh' : k + 4 = q + 1 := by omega
          rw [hh'] at hm
          nlinarith only [hm]
        have h₂ : q ∣ m + 1 := h₁ ▸ dvd_mul_right q (q + 2)
        have h₃ : q ∣ 1 := (Nat.dvd_add_iff_right hqm).2 h₂
        have := Nat.le_of_dvd (by decide : 0 < 1) h₃
        omega
    have hfact (N i : ℕ) (hi : i * q ≤ N) : q ^ i ∣ N.factorial := by
      induction N generalizing i with
      | zero =>
        have hi0 : i = 0 := by nlinarith only [hi, Nat.mul_le_mul_left i hq7]
        simp [hi0]
      | succ N ih =>
        rw [Nat.factorial_succ]
        by_cases h : i * q ≤ N
        · exact dvd_mul_of_dvd_right (ih i h) _
        · cases i with
          | zero => simp
          | succ i =>
            change (i + 1) * q ≤ N + 1 at hi
            change ¬ (i + 1) * q ≤ N at h
            have hh : (i + 1) * q = N + 1 := by omega
            have hh' : i * q ≤ N := by rw [Nat.add_mul, one_mul] at hh; omega
            have hdq : q ∣ N + 1 := ⟨i + 1, by simpa [Nat.mul_comm] using hh.symm⟩
            simpa [pow_succ, Nat.mul_comm] using Nat.mul_dvd_mul hdq (ih i hh')
    have hcop : Nat.Coprime q 2 := by
      have hh : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
      exact (hq.coprime_iff_not_dvd).2 hh
    have hpow (i : ℕ) (hi : i * q ≤ k + 1) : q ^ i ∣ g := by
      induction i with
      | zero => simp
      | succ i ih =>
        change (i + 1) * q ≤ k + 1 at hi
        have hi' : i * q ≤ k + 1 := by
          have hh := hi
          rw [Nat.add_mul, one_mul] at hh
          omega
        have hmi : q ^ (i + 1) ∣ m := by
          rw [← he, pow_succ, Nat.mul_comm (q ^ i) q]
          exact Nat.mul_dvd_mul (show q ∣ a from ⟨t, ht⟩) (ih hi')
        have hbi : q ^ (i + 1) ∣ 2 * b := by
          rw [hb]
          exact dvd_add (dvd_mul_of_dvd_left hmi _) (dvd_mul_of_dvd_right (hfact _ _ hi) _)
        exact Nat.dvd_gcd hmi ((hcop.pow_left _).dvd_of_dvd_mul_left hbi)
    let l := (k + 1) / q
    have hl : l * q ≤ k + 1 := Nat.div_mul_le_self _ _
    have hl1 : 1 ≤ l := (Nat.le_div_iff_mul_le (by omega : 0 < q)).2 (by simpa using hqle)
    have hlt' : k + 4 ≤ (l + 1) * q + 2 := by
      have hh := Nat.mod_add_div (k + 1) q
      have hh' := Nat.mod_lt (k + 1) (by omega : 0 < q)
      change (k + 1) % q + q * l = k + 1 at hh
      rw [Nat.mul_comm q l] at hh
      rw [Nat.add_mul, one_mul]
      omega
    have hbound (j : ℕ) : ((j + 2) * q + 2) ^ 2 < 7 * q ^ (j + 2) := by
      induction j with
      | zero =>
        change (2 * q + 2) ^ 2 < 7 * q ^ 2
        have hu : 2 * (2 * q + 2) ≤ 5 * q := by omega
        have hs := Nat.mul_le_mul hu hu
        have hpq : 0 < q * q := Nat.mul_pos (by omega) (by omega)
        nlinarith only [hs, hpq]
      | succ j ih =>
        change ((j + 1 + 2) * q + 2) ^ 2 < 7 * q ^ (j + 1 + 2)
        let x := (j + 2) * q + 2
        let y := (j + 1 + 2) * q + 2
        change x ^ 2 < 7 * q ^ (j + 2) at ih
        change y ^ 2 < 7 * q ^ (j + 1 + 2)
        have hxq : q ≤ x := by
          have hh := Nat.mul_le_mul_right q (show 1 ≤ j + 2 by omega)
          rw [one_mul] at hh
          dsimp only [x]
          omega
        have hy : y = x + q := by dsimp only [x, y]; ring
        have hy2 : y ≤ 2 * x := by omega
        have hs : y ^ 2 ≤ 4 * x ^ 2 := by
          have hh := Nat.mul_le_mul hy2 hy2
          nlinarith only [hh]
        rw [show j + 1 + 2 = j + 2 + 1 by omega, pow_succ]
        calc
          y ^ 2 ≤ 4 * x ^ 2 := hs
          _ < 4 * (7 * q ^ (j + 2)) := by omega
          _ ≤ q * (7 * q ^ (j + 2)) := Nat.mul_le_mul_right _ (by omega)
          _ = 7 * (q ^ (j + 2) * q) := by ring
    have hlow : 7 * q ^ (l + 1) ≤ m := by
      obtain ⟨v, hv⟩ := hpow l hl
      have hv' : g = q ^ l * v := hv
      have hv1 : 1 ≤ v := by
        by_contra! hh
        have hz : v = 0 := by omega
        simp [hz] at hv'
        omega
      have hvg : q ^ l ≤ g := by
        rw [hv']
        simpa using Nat.mul_le_mul_left (q ^ l) hv1
      rw [← he, ht, pow_succ]
      calc
        7 * (q ^ l * q) = (q * 7) * q ^ l := by ring
        _ ≤ (q * t) * g := Nat.mul_le_mul (Nat.mul_le_mul_left q ht7) hvg
    obtain ⟨j, hj⟩ : ∃ j : ℕ, l = j + 1 := ⟨l - 1, by omega⟩
    have hupper : (k + 4) ^ 2 ≤ ((l + 1) * q + 2) ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hlt' hlt'
    rw [hj] at hlow hupper
    have hh := hbound j
    change 7 * q ^ (j + 2) ≤ m at hlow
    change (k + 4) ^ 2 ≤ ((j + 2) * q + 2) ^ 2 at hupper
    omega

private lemma prime_of_no_small_prime_divisor (m : ℕ) (hm : 1 < m)
    (h : ∀ p : ℕ, Nat.Prime p → p < m → ¬ p ∣ m) : Nat.Prime m := by
  have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
  have hd : m.minFac ∣ m := Nat.minFac_dvd m
  have hle : m.minFac ≤ m := Nat.le_of_dvd (by omega) hd
  have hge : m ≤ m.minFac := Nat.le_of_not_gt (fun hlt => h m.minFac hp hlt hd)
  rwa [le_antisymm hle hge] at hp

/--
Conjecture 1 (OEIS A363102): For all $n \ge 3$, $a(n) = 1$ or $a(n)$ is prime.
-/
theorem a_eq_one_or_prime : ∀ n : ℕ, 3 ≤ n → a n = 1 ∨ Nat.Prime (a n) := by
  intro n hn
  by_cases h : a n = 1
  · exact Or.inl h
  · have hpos := term_pos n hn
    exact Or.inr (prime_of_no_small_prime_divisor (a n) (by omega) (fun p hp hlt => no_small_prime_divisor n p hn hp hlt))

end OeisA363102
