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

/-!
# Challenge: Primality of OEIS A363102 for $n \ge 3$

Statement-only module reproducing verbatim the definitions `a051403`, `a`, and theorem
`a_eq_one_or_prime` from `FormalConjectures/OEIS/363102.lean` in
`google-deepmind/formal-conjectures` at commit `339eb89fa3ccad70e71e864ec31b33ec5810345e`
(omitting upstream repository metadata attributes and small-value test lemmas).

Scope: formalizes Conjecture 1 of OEIS A363102 in terms of the closed-form sequence
$a(n) = (n^2 - 2) / \gcd(n^2 - 2, 2 \cdot A051403(n-3) + n \cdot A051403(n-4))$ for $n \ge 3$.
Equivalence with the defining continued fraction denominator and Conjecture 2 (prime
multiplicities) are out of scope.

*References:*
- [A363102](https://oeis.org/A363102) (CC-BY-SA-4.0)
- [A051403](https://oeis.org/A051403) (CC-BY-SA-4.0)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
- [arxiv/2608.11941](https://arxiv.org/abs/2608.11941) *OEIS Open: How many conjectures can language models turn into theorems?* by Tom Adamczewski
-/

@[expose] public section

namespace OeisA363102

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

/--
Conjecture 1 (OEIS A363102): For all $n \ge 3$, $a(n) = 1$ or $a(n)$ is prime.
-/
theorem a_eq_one_or_prime : ∀ n : ℕ, 3 ≤ n → a n = 1 ∨ Nat.Prime (a n) := by
  sorry

end OeisA363102
