# OEIS A363102: Primality of $a(n)$ for $n \ge 3$

Standalone, sorry-free Lean 4 / Mathlib formalization proving Conjecture 1 of [OEIS A363102](https://oeis.org/A363102), matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjectures/OEIS/363102.lean) verbatim:

```lean
theorem a_eq_one_or_prime : ∀ n : ℕ, 3 ≤ n → a n = 1 ∨ Nat.Prime (a n)
```

where $a(n) = \dfrac{n^2 - 2}{\gcd\bigl(n^2 - 2,\, 2 \cdot A051403(n - 3) + n \cdot A051403(n - 4)\bigr)}$ and $A051403(n) = \dfrac{(n + 2)\sum_{k=0}^n k!}{2}$.

Equivalence of this closed-form formula with the defining finite continued fraction denominator and OEIS A363102 Conjecture 2 (prime multiplicities) are out of scope.

## Proof Overview

- For $n = 3$, $a(3) = 7$ is prime directly.
- For $n = k + 4$ ($k \in \mathbb{N}$), set $m = (k + 4)^2 - 2$, $b = 2 \cdot A051403(k + 1) + (k + 4) \cdot A051403(k)$, $g = \gcd(m, b)$, and $a = m / g > 0$.
- Modulo $3$, $5$, and $4$ checks show that none of $2, 3, 5$ divides $a$. Hence if $a > 1$ is composite, its least prime factor $q = \mathrm{minFac}(a)$ and cofactor $t = a / q$ both satisfy $q \ge 7$ and $t \ge 7$.
- From $q \mid m = (k + 4)^2 - 2$ and $q^2 \le m$, ruling out $q \in \{k + 2, k + 3\}$ gives $q \le k + 1$.
- Using $2 b = m \sum_{i=0}^{k} i! + 2(k + 3)(k + 1)!$ and $q^i \mid (k + 1)!$ for $i q \le k + 1$, induction yields $q^l \mid g$ for $l = \lfloor (k + 1) / q \rfloor \ge 1$.
- Combining $m = a g = q t g \ge 7 q^{l+1}$ with $k + 4 \le (l + 1) q + 2$ yields $7 q^{l+1} \le m < (k + 4)^2 \le ((l + 1)q + 2)^2$, contradicting $((j + 2)q + 2)^2 < 7 q^{j+2}$ for $q \ge 7$ and all $j \ge 0$.

## Repository Layout

- `Challenge.lean`: Minimal Mathlib-only statement surface (`a051403`, `a`, and `a_eq_one_or_prime` with `sorry`).
- `Solution.lean`: Complete sorry-free Lean 4.35.0 proof of `OeisA363102.a_eq_one_or_prime`.
- `comparator.json`: Palomar / Comparator specification verifying `Solution` against `Challenge` using only standard axioms.
- `formalization.yaml`: Structured provenance, OEIS/arXiv citations, AI-disclosure, and scope metadata.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Pinned Lean v4.35.0 / Mathlib v4.35.0 build environment.
- `LICENSE` & `NOTICE`: Apache-2.0 repository license and CC-BY-SA-4.0 attribution for OEIS A363102 / A051403 text.

## Verification

With `elan`, `lake`, and `bwrap` installed (Linux):

```bash
lake exe cache get
lake build
```

To verify axioms directly in Lean:

```lean
import Solution
#print axioms OeisA363102.a_eq_one_or_prime
-- [propext, Classical.choice, Quot.sound]
```

And to verify against `Challenge.lean` with `lake comparator`:

```bash
lake comparator --config comparator.json
```

## License & Attribution

Repository Lean code is licensed under the Apache License, Version 2.0 (see `LICENSE`). Mathematical definitions and conjecture descriptions originating from OEIS entries [A363102](https://oeis.org/A363102) and [A051403](https://oeis.org/A051403) are used under [CC-BY-SA-4.0](https://creativecommons.org/licenses/by-sa/4.0/) (see `NOTICE`).
