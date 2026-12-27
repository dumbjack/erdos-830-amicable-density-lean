# Erdős Problem 830 — Zero Asymptotic Density of Amicable Pairs (`erdos_830.variants.erdos`)

Standalone Lean 4 formalization by **Gemini Neon** (maintained by 洪浩淼 / Hong Haomiao, `@dumbjack`) of `Erdos830.erdos_830.variants.erdos` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/830.lean) (upstream commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Target Theorem

Let $\sigma(n)$ denote the sum-of-divisors function. Two distinct positive integers $a, b$ form an *amicable pair* (`IsAmicable a b`) if $\sigma(a) = \sigma(b) = a + b$. Let $A(x)$ count the number of amicable pairs with $1 \le a \le b \le x$.

- `Erdos830.erdos_830.variants.erdos`: $A(x) = o(x)$ as $x \to \infty$ (P. Erdős, *On amicable numbers*, Publ. Math. Debrecen **4** (1955), 108–111).

## Proof Overview

The proof in `Solution.lean` is completely self-contained over Mathlib 4 (`v4.36.0`) and follows Erdős's 1955 elementary statistical argument (see also Pollack–Pomerance's exposition):

1. **Divergence of prime reciprocals in arithmetic progressions** (`not_summable_prime_inv_mod`, `exists_finset_primes_mod_prod_le`): Derived directly from Mathlib's `LSeries_residueClass_lower_bound` and `summable_residueClass_non_primes_div` via a dyadic telescoping bound $\sum_{k=0}^{K-1} (2^k u_0) e^{-2^k u_0} \le 2$ (without integration).
2. **Periodic totient sieve & square-prime union bound** (`card_not_dvd_finset_primes`, `card_dvd_sq_finset_le`): For any finite set of primes $P$ with $p \ge Q \ge 2$, the count of $n \le N$ coprime to $\prod_{p \in P} p$ is at most $N \prod_{p \in P} (1 - 1/p) + \prod_{p \in P} p$, and the count divisible by $p^2$ for some $p \in P$ is at most $N/(Q - 1)$.
3. **Markov tail bound for $h(n) = \sigma(n)/n$** (`card_tail_ge_le`): Writing $h_y(n) = \sum_{d \mid n,\, d \le y} 1/d$, the tail $h(n) - h_y(n)$ has average at most $1/y$ over $n \in [1, N]$, so $|\{n \le N : h(n) - h_y(n) \ge \delta\}| \le N / (\delta y)$.
4. **Narrow-band injectivity** (`card_band_with_exact_prime_le`): For $\delta = (P_{\max}(P_{\max}+1))^{-1}$, the map $n \mapsto n/p(n)$ (dividing by an exact prime factor $p \in P_1$) is injective on $\{n \le N : 2 \le h(n) \le 2 + \delta\}$, bounding the remaining band count by $N/Q$.
5. **Assembly**: For any amicable pair $1 \le a < b \le N$, we have $h(a) > 2 > h(b)$. If $M = \operatorname{lcm}(1, \dots, y)$ divides $\sigma(a) = a + b$, then $a$ and $b$ share all divisors $d \le y$, forcing $h_y(a) = h_y(b) \le h(b) < 2$. Hence every such $a$ lies in one of three negligible sets: $M \nmid \sigma(a)$ (controlled by primes $p \equiv -1 \pmod M$), $h(a) - h_y(a) \ge \delta$, or $2 \le h(a) \le 2 + \delta$.

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only (0 `sorry`, 0 warnings in `Solution.lean`).

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao, `@dumbjack`)
- **Original mathematical work**: Paul Erdős (1955)
- **Statement source**: `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/830.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`)
- **License**: Apache-2.0
