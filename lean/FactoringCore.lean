import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators

namespace DeterministicFactoring

/-!
# Core Algebraic, Number-Theoretic, and Geometric Lemmas
Machine-checked in Lean 4 (v4.35.0) with Mathlib.

Covers:
1. Automatic reduction of general composite integer factoring to distinct odd semiprimes
   after Pollard–Strassen screening through `X` with `X^3 > N`.
2. Exact Abelian order combination (`ord(x * y) = d1 * d2` for coprime orders and
   `lcm`-order construction in any commutative group, including `(ZMod N)ˣ`).
3. Coprime-wheel projected subgroup order bound (`∏ gcd(H, m_i^2) ∣ H`).
4. Exact Fermat trace congruence (`a*q + b*p ≡ a*N + b (mod p-1)`).
5. Exact quadratic-image expansion in `ZMod (m^2 * l)` for `l ∣ m`.
6. Exact-`d` exceptional-class multiplicity bound (`≤ 2^(r - ω(d)) * d`).
7. Slab trace width bound and `a ≠ 0` threshold (`x > 2 * √(N / z)`).
-/

/-! ## Section 1: Automatic Semiprime Reduction After Prefix Screening -/

/-- If `N ≥ 2` is not prime, not a square, and has no prime factor `≤ X` where `X^3 ≥ N`,
then `N = p * q` for two distinct primes `X < p < q` with `p^2 < N`. -/
theorem semiprime_after_prefix
    {N X : ℕ} (hN2 : 2 ≤ N) (hNotPrime : ¬ Nat.Prime N)
    (hNotSq : ∀ a : ℕ, a * a ≠ N)
    (hNoSmall : ∀ p : ℕ, Nat.Prime p → p ∣ N → X < p)
    (hCube : N ≤ X ^ 3) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ X < p ∧ p < q ∧ p * q = N ∧ p ^ 2 < N := by
  have hN1 : N ≠ 1 := by omega
  let p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hN1
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_gt : X < p := hNoSmall p hp hp_dvd
  rcases hp_dvd with ⟨q, hq_eq⟩
  have hq_ne_zero : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq_eq
    omega
  have hq_ne_one : q ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hq_eq
    exact hNotPrime (hq_eq ▸ hp)
  have hq_prime : Nat.Prime q := by
    by_contra hq_not
    let r := q.minFac
    have hr : Nat.Prime r := Nat.minFac_prime hq_ne_one
    have hr_dvd_q : r ∣ q := Nat.minFac_dvd q
    rcases hr_dvd_q with ⟨s, hs_eq⟩
    have hs_ne_zero : s ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hs_eq
      exact hq_ne_zero hs_eq
    have hs_ne_one : s ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hs_eq
      exact hq_not (hs_eq ▸ hr)
    let t := s.minFac
    have ht : Nat.Prime t := Nat.minFac_prime hs_ne_one
    have ht_dvd_s : t ∣ s := Nat.minFac_dvd s
    have hr_dvd_N : r ∣ N := by
      rw [hq_eq, hs_eq]
      exact ⟨p * s, by ring⟩
    have ht_dvd_N : t ∣ N := by
      rcases ht_dvd_s with ⟨u, hu⟩
      rw [hq_eq, hs_eq, hu]
      exact ⟨p * r * u, by ring⟩
    have hr_gt : X < r := hNoSmall r hr hr_dvd_N
    have ht_gt : X < t := hNoSmall t ht ht_dvd_N
    have ht_le_s : t ≤ s := Nat.le_of_dvd (Nat.pos_of_ne_zero hs_ne_zero) ht_dvd_s
    have hX_lt_s : X < s := lt_of_lt_of_le ht_gt ht_le_s
    have h1 : X + 1 ≤ p := hp_gt
    have h2 : X + 1 ≤ r := hr_gt
    have h3 : X + 1 ≤ s := hX_lt_s
    have hprod_lt : X ^ 3 < p * (r * s) := by
      have hX1 : X ^ 3 < (X + 1) ^ 3 := by nlinarith
      have hmul : (X + 1) ^ 3 ≤ p * (r * s) := by
        have h23 : (X + 1) * (X + 1) ≤ r * s := Nat.mul_le_mul h2 h3
        calc (X + 1) ^ 3 = (X + 1) * ((X + 1) * (X + 1)) := by ring
          _ ≤ p * (r * s) := Nat.mul_le_mul h1 h23
      exact lt_of_lt_of_le hX1 hmul
    rw [← hs_eq, ← hq_eq] at hprod_lt
    omega
  have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le (by rw [hq_eq]; exact dvd_mul_left q p)
  have hp_ne_q : p ≠ q := by
    intro heq
    apply hNotSq p
    rw [heq] at hq_eq
    simpa [heq] using hq_eq.symm
  have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q hp_ne_q
  have hp2_lt : p ^ 2 < N := by
    rw [hq_eq, sq]
    exact Nat.mul_lt_mul_of_pos_left hp_lt_q hp.pos
  exact ⟨p, q, hp, hq_prime, hp_gt, hp_lt_q, hq_eq.symm, hp2_lt⟩

/-! ## Section 2: Abelian Order Combination and Coprime Wheel Projection -/

/-- In any commutative monoid, elements of coprime finite orders multiply to the product of orders. -/
theorem orderOf_mul_of_coprime {G : Type*} [CommMonoid G] {x y : G}
    (hcop : Nat.Coprime (orderOf x) (orderOf y)) :
    orderOf (x * y) = orderOf x * orderOf y :=
  Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all x y) hcop

/-- Given two positive natural numbers `a, b`, there exist divisors `d₁ ∣ a` and `d₂ ∣ b`
that are coprime and satisfy `d₁ * d₂ = Nat.lcm a b`. -/
lemma exists_coprime_divisors_mul_eq_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ d₁ d₂ : ℕ, d₁ ∣ a ∧ d₂ ∣ b ∧ Nat.Coprime d₁ d₂ ∧ d₁ * d₂ = Nat.lcm a b := by
  have h1 : ∀ p : ℕ, p.Prime →
      (a.factorization p ≤ b.factorization p ∨ b.factorization p < a.factorization p) := by
    intro p _; exact le_or_gt _ _
  classical
  let L := Nat.lcm a b
  have hL : L ≠ 0 := Nat.lcm_ne_zero ha.ne' hb.ne'
  let S₁ := L.primeFactors.filter (fun p => b.factorization p < a.factorization p)
  let S₂ := L.primeFactors.filter (fun p => a.factorization p ≤ b.factorization p)
  let d₁ := ∏ p ∈ S₁, p ^ (a.factorization p)
  let d₂ := ∏ p ∈ S₂, p ^ (b.factorization p)
  have hd₁_dvd : d₁ ∣ a := by
    have hprod_a : ∏ p ∈ a.primeFactors, p ^ (a.factorization p) = a := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self ha.ne'
    rw [← hprod_a]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    simp only [S₁, Finset.mem_filter, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primeFactors]
    refine ⟨hp.1.1, ?_, ha.ne'⟩
    have hpos : 0 < a.factorization p := lt_of_le_of_lt (Nat.zero_le _) hp.2
    exact (Nat.Prime.dvd_iff_one_le_factorization hp.1.1 ha.ne').2 hpos
  have hd₂_dvd : d₂ ∣ b := by
    have hprod_b : ∏ p ∈ b.primeFactors, p ^ (b.factorization p) = b := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hb.ne'
    rw [← hprod_b]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    simp only [S₂, Finset.mem_filter, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primeFactors]
    refine ⟨hp.1.1, ?_, hb.ne'⟩
    have hLpos : 0 < L.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hp.1.1 hL).1 hp.1.2.1
    rw [Nat.factorization_lcm ha.ne' hb.ne', Finsupp.sup_apply] at hLpos
    have hmax : max (a.factorization p) (b.factorization p) = b.factorization p := max_eq_right hp.2
    rw [hmax] at hLpos
    exact (Nat.Prime.dvd_iff_one_le_factorization hp.1.1 hb.ne').2 hLpos
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter] at hp1 hp2
    omega
  have hcop : Nat.Coprime d₁ d₂ := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hp_prime : p.Prime := (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hp).1).1
    have hq_prime : q.Prime := (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hq).1).1
    have hne : p ≠ q := by
      intro heq
      subst heq
      exact Finset.disjoint_left.1 hdisj hp hq
    exact ((hp_prime.coprime_iff_not_dvd).2 (fun h => hne (hq_prime.eq_one_or_self_of_dvd p h |>.resolve_left hp_prime.ne_one))).pow _ _
  have hmul : d₁ * d₂ = L := by
    have hLprod : ∏ p ∈ L.primeFactors, p ^ (L.factorization p) = L := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hL
    have hunion : S₁ ∪ S₂ = L.primeFactors := by
      ext p
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hlt : b.factorization p < a.factorization p
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, le_of_not_gt hlt⟩
    rw [← hLprod, ← hunion, Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      have hlt : b.factorization p < a.factorization p := (Finset.mem_filter.1 hp).2
      rw [Nat.factorization_lcm ha.ne' hb.ne', Finsupp.sup_apply, max_eq_left (le_of_lt hlt)]
    · apply Finset.prod_congr rfl
      intro p hp
      have hle : a.factorization p ≤ b.factorization p := (Finset.mem_filter.1 hp).2
      rw [Nat.factorization_lcm ha.ne' hb.ne', Finsupp.sup_apply, max_eq_right hle]
  exact ⟨d₁, d₂, hd₁_dvd, hd₂_dvd, hcop, hmul⟩

/-- In any commutative group (such as `(ZMod N)ˣ`), two finite-order elements combine into
a single element whose order is the exact `lcm` of their orders. -/
theorem exists_orderOf_lcm {G : Type*} [CommGroup G] [Finite G] (a b : G)
    (ha : 0 < orderOf a) (hb : 0 < orderOf b) :
    ∃ u v : ℕ, orderOf (a ^ u * b ^ v) = Nat.lcm (orderOf a) (orderOf b) := by
  rcases exists_coprime_divisors_mul_eq_lcm ha hb with ⟨d₁, d₂, hd₁, hd₂, hcop, hmul⟩
  rcases hd₁ with ⟨u, hu⟩
  rcases hd₂ with ⟨v, hv⟩
  refine ⟨u, v, ?_⟩
  have hu_pos : 0 < u := by
    by_contra h0
    have : u = 0 := by omega
    rw [this, mul_zero] at hu
    omega
  have hv_pos : 0 < v := by
    by_contra h0
    have : v = 0 := by omega
    rw [this, mul_zero] at hv
    omega
  have hord_a : orderOf (a ^ u) = d₁ := by
    rw [orderOf_pow, hu, Nat.gcd_eq_right (dvd_mul_left u d₁), Nat.mul_div_cancel d₁ hu_pos]
  have hord_b : orderOf (b ^ v) = d₂ := by
    rw [orderOf_pow, hv, Nat.gcd_eq_right (dvd_mul_left v d₂), Nat.mul_div_cancel d₂ hv_pos]
  rw [orderOf_mul_of_coprime (by rwa [hord_a, hord_b]), hord_a, hord_b, hmul]

/-- Pairwise coprime integers have pairwise coprime squares, so the product of `gcd(H, m_i^2)`
divides `H`. -/
theorem prod_gcd_sq_dvd {ι : Type*} (s : Finset ι) (m : ι → ℕ) (H : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    (∏ i ∈ s, Nat.gcd H ((m i) ^ 2)) ∣ H := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_t : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Nat.Coprime (m i) (m j) :=
      fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have h1 : Nat.gcd H ((m a) ^ 2) ∣ H := Nat.gcd_dvd_left _ _
    have h2 : (∏ i ∈ t, Nat.gcd H ((m i) ^ 2)) ∣ H := ih hcop_t
    have hcop_prod : Nat.Coprime (Nat.gcd H ((m a) ^ 2)) (∏ i ∈ t, Nat.gcd H ((m i) ^ 2)) := by
      apply Nat.Coprime.prod_right
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have hmi : Nat.Coprime ((m a) ^ 2) ((m i) ^ 2) :=
        (hcop a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) hne).pow 2 2
      exact (hmi.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    exact hcop_prod.mul_dvd_of_dvd_of_dvd h1 h2

/-- Pigeonhole projection lemma: among `s ≥ 1` pairwise coprime wheels `m_i`, at least one
satisfies `gcd(H, m_i^2)^s ≤ H`, hence for `s = 6` the projected order `H / gcd(H, m_i^2)`
satisfies `(H / gcd(H, m_i^2))^6 ≥ H^5`. -/
theorem coprime_wheels_projected_order {s : ℕ} (hs : 0 < s) (m : Fin s → ℕ) {H : ℕ} (hH : 0 < H)
    (hcop : ∀ i j : Fin s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ i : Fin s, (Nat.gcd H ((m i) ^ 2)) ^ s ≤ H ∧
      H ^ (s - 1) ≤ (H / Nat.gcd H ((m i) ^ 2)) ^ s := by
  have hdvd : (∏ i : Fin s, Nat.gcd H ((m i) ^ 2)) ∣ H :=
    prod_gcd_sq_dvd Finset.univ m H (fun i _ j _ hij => hcop i j hij)
  have hprod_le : (∏ i : Fin s, Nat.gcd H ((m i) ^ 2)) ≤ H := Nat.le_of_dvd hH hdvd
  have hne : (Finset.univ : Finset (Fin s)).Nonempty :=
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ (fun j => Nat.gcd H ((m j) ^ 2)) hne
  have hpow_le : (Nat.gcd H ((m i) ^ 2)) ^ s ≤ ∏ j : Fin s, Nat.gcd H ((m j) ^ 2) := by
    calc (Nat.gcd H ((m i) ^ 2)) ^ s
        = ∏ _j : Fin s, Nat.gcd H ((m i) ^ 2) := by simp
      _ ≤ ∏ j : Fin s, Nat.gcd H ((m j) ^ 2) :=
          Finset.prod_le_prod (fun j _ => hi_min j (Finset.mem_univ j))
  have hg_le : (Nat.gcd H ((m i) ^ 2)) ^ s ≤ H := le_trans hpow_le hprod_le
  refine ⟨i, hg_le, ?_⟩
  set g := Nat.gcd H ((m i) ^ 2)
  have hg_dvd : g ∣ H := Nat.gcd_dvd_left _ _
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd hH
  have hdiv_mul : (H / g) * g = H := Nat.div_mul_cancel hg_dvd
  have hstep : H ^ (s - 1) * g ^ s ≤ (H / g) ^ s * g ^ s := by
    rw [← mul_pow, hdiv_mul]
    calc H ^ (s - 1) * g ^ s ≤ H ^ (s - 1) * H := Nat.mul_le_mul_left _ hg_le
      _ = H ^ s := by
        cases s with
        | zero => omega
        | succ k => simp [pow_succ]
  exact Nat.le_of_mul_le_mul_right hstep (pow_pos hg_pos s)

/-! ## Section 3: Fermat Trace Congruence and Exact Quadratic-Image Expansion -/

/-- Exact divisibility behind Fermat's trace identity: for any `N = p * q`,
`(p - 1) ∣ (a * N + b - (a * q + b * p))` in `ℤ`. -/
theorem fermat_trace_exponent_dvd (p q a b : ℤ) :
    (p - 1) ∣ (a * (p * q) + b - (a * q + b * p)) := by
  refine ⟨a * q - b, ?_⟩
  ring

/-- Consequently, for any unit `g ∈ (ZMod p)ˣ` with prime `p`, `g^(a*q + b*p) = g^(a*N + b)`. -/
theorem fermat_trace_zpow_eq {p : ℕ} [Fact p.Prime] (q a b : ℤ) (g : (ZMod p)ˣ) :
    g ^ (a * q + b * (p : ℤ)) = g ^ (a * ((p : ℤ) * q) + b) := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hpow1 : g ^ ((p : ℤ) - 1) = 1 := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    have hcast : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by omega
    rw [hcast, zpow_natCast, ← hcard, pow_card_eq_one]
  have hdiff : a * ((p : ℤ) * q) + b = (a * q + b * (p : ℤ)) + ((p : ℤ) - 1) * (a * q - b) := by
    ring
  conv_rhs => rw [hdiff, zpow_add, zpow_mul, hpow1, one_zpow, mul_one]

/-- Exact quadratic-image expansion in `ZMod (m^2 * l)` when `l ∣ m`:
if `t` is a unit in `ZMod (m^2 * l)`, then `(t + m*u)` is a unit with exact inverse
`t⁻¹ - m*u*t⁻² + m²*u²*t⁻³`, and the trace difference is a pure quadratic in `u`! -/
theorem quadratic_image_expansion {m l : ℕ} (hlm : l ∣ m)
    (a N b u : ZMod (m ^ 2 * l)) (t : (ZMod (m ^ 2 * l))ˣ) :
    let tv : ZMod (m ^ 2 * l) := (t : ZMod (m ^ 2 * l))
    let ti : ZMod (m ^ 2 * l) := ((t⁻¹ : (ZMod (m ^ 2 * l))ˣ) : ZMod (m ^ 2 * l))
    let t' : ZMod (m ^ 2 * l) := tv + (m : ZMod (m ^ 2 * l)) * u
    let inv_t' : ZMod (m ^ 2 * l) :=
      ti - (m : ZMod (m ^ 2 * l)) * u * ti ^ 2 + (m : ZMod (m ^ 2 * l)) ^ 2 * u ^ 2 * ti ^ 3
    t' * inv_t' = 1 ∧
    (a * N * inv_t' + b * t') - (a * N * ti + b * tv)
      = (m : ZMod (m ^ 2 * l)) * u * (b - a * N * ti ^ 2)
        + (m : ZMod (m ^ 2 * l)) ^ 2 * u ^ 2 * (a * N * ti ^ 3) := by
  have hm3 : ((m : ZMod (m ^ 2 * l)) ^ 3) = 0 := by
    rcases hlm with ⟨k, hk⟩
    have hdvd : (m ^ 2 * l) ∣ m ^ 3 := by
      refine ⟨k, ?_⟩
      calc m ^ 3 = m ^ 2 * m := by ring
        _ = m ^ 2 * (l * k) := by rw [hk]
        _ = m ^ 2 * l * k := by ring
    exact_mod_cast (ZMod.natCast_eq_zero_iff (m ^ 3) (m ^ 2 * l)).2 hdvd
  have ht : (t : ZMod (m ^ 2 * l)) * ((t⁻¹ : (ZMod (m ^ 2 * l))ˣ) : ZMod (m ^ 2 * l)) = 1 :=
    Units.mul_inv t
  constructor
  · set tv : ZMod (m ^ 2 * l) := (t : ZMod (m ^ 2 * l))
    set ti : ZMod (m ^ 2 * l) := ((t⁻¹ : (ZMod (m ^ 2 * l))ˣ) : ZMod (m ^ 2 * l))
    calc (tv + (m : ZMod (m ^ 2 * l)) * u) *
          (ti - (m : ZMod (m ^ 2 * l)) * u * ti ^ 2 + (m : ZMod (m ^ 2 * l)) ^ 2 * u ^ 2 * ti ^ 3)
        = (tv * ti)
          + (m : ZMod (m ^ 2 * l)) * u * (1 - tv * ti) * ti
          + (m : ZMod (m ^ 2 * l)) ^ 2 * u ^ 2 * (tv * ti - 1) * ti ^ 2
          + (m : ZMod (m ^ 2 * l)) ^ 3 * u ^ 3 * ti ^ 3 := by ring
      _ = 1 := by rw [ht, hm3]; ring
  · ring

/-! ## Section 4: Exact-`d` Multiplicity Bound and Slab Trace Width -/

/-- Over a field `ZMod l` (`l` prime), `b' * σ^2 = c` with `b' ≠ 0` has at most `2` solutions. -/
theorem card_quad_cong_prime_le_two {l : ℕ} [Fact l.Prime] {b' c : ZMod l} (hb' : b' ≠ 0) :
    (Finset.univ.filter (fun σ : ZMod l => b' * σ ^ 2 = c)).card ≤ 2 := by
  classical
  set S := Finset.univ.filter (fun σ : ZMod l => b' * σ ^ 2 = c)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨σ₀, hσ₀⟩
    have hσ₀_eq : b' * σ₀ ^ 2 = c := (Finset.mem_filter.1 hσ₀).2
    have hsub : S ⊆ ({σ₀, -σ₀} : Finset (ZMod l)) := by
      intro σ hσ
      have hσ_eq : b' * σ ^ 2 = c := (Finset.mem_filter.1 hσ).2
      have hdiff : b' * ((σ - σ₀) * (σ + σ₀)) = 0 := by
        calc b' * ((σ - σ₀) * (σ + σ₀)) = b' * σ ^ 2 - b' * σ₀ ^ 2 := by ring
          _ = c - c := by rw [hσ_eq, hσ₀_eq]
          _ = 0 := sub_self c
      rcases mul_eq_zero.1 hdiff with h | h
      · exact absurd h hb'
      · rcases mul_eq_zero.1 h with h1 | h2
        · simp [sub_eq_zero.1 h1]
        · simp [eq_neg_of_add_eq_zero_left h2]
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp

lemma prod_primes_pos (P : Finset ℕ) (hP : ∀ l ∈ P, Nat.Prime l) : 0 < ∏ l ∈ P, l :=
  Finset.prod_pos (fun l hl => (hP l hl).pos)

private lemma card_quad_cong_congr {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁ = m₂) (a b N : ℤ) :
    (Finset.univ.filter (fun σ : ZMod m₁ =>
      (b : ZMod m₁) * σ ^ 2 = (a : ZMod m₁) * (N : ZMod m₁))).card
    = (Finset.univ.filter (fun σ : ZMod m₂ =>
      (b : ZMod m₂) * σ ^ 2 = (a : ZMod m₂) * (N : ZMod m₂))).card := by
  subst h
  rfl

/-- CRT solution-count bound: for a squarefree product `m = ∏ l ∈ P, l` of distinct primes,
any integers `a, b, N` with `gcd(N, m) = 1`, the number of residues `σ ∈ ZMod m` satisfying
`b * σ^2 = a * N` is at most `2^(P.card - D.card) * (∏ l ∈ D, l)`, where `D = {l ∈ P | (l : ℤ) ∣ a}`. -/
theorem exact_d_class_multiplicity (P : Finset ℕ) (hP : ∀ l ∈ P, Nat.Prime l)
    (a b N : ℤ) (hN : ∀ l ∈ P, ¬ ((l : ℤ) ∣ N)) :
    let m : ℕ := ∏ l ∈ P, l
    letI : NeZero m := ⟨(prod_primes_pos P hP).ne'⟩
    let D : Finset ℕ := P.filter (fun l : ℕ => (l : ℤ) ∣ a)
    (Finset.univ.filter (fun σ : ZMod m =>
      (b : ZMod m) * σ ^ 2 = (a : ZMod m) * (N : ZMod m))).card
      ≤ 2 ^ (P.card - D.card) * (∏ l ∈ D, l) := by
  classical
  induction P using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty, Nat.sub_self, pow_zero,
      mul_one]
    calc _ ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
      _ = 1 := ZMod.card 1
  | @insert l Q hl ih =>
    have hl_prime : Nat.Prime l := hP l (Finset.mem_insert_self l Q)
    have : Fact l.Prime := ⟨hl_prime⟩
    have : NeZero l := ⟨hl_prime.ne_zero⟩
    have hQ : ∀ q ∈ Q, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hNQ : ∀ q ∈ Q, ¬ ((q : ℤ) ∣ N) := fun q hq => hN q (Finset.mem_insert_of_mem hq)
    set mQ : ℕ := ∏ q ∈ Q, q
    have : NeZero mQ := ⟨(prod_primes_pos Q hQ).ne'⟩
    have : NeZero (l * mQ) := ⟨mul_ne_zero hl_prime.ne_zero (prod_primes_pos Q hQ).ne'⟩
    have : NeZero (∏ q ∈ insert l Q, q) := ⟨(prod_primes_pos (insert l Q) hP).ne'⟩
    have hcop : Nat.Coprime l mQ := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq_prime : Nat.Prime q := hQ q hq
      have hne : l ≠ q := fun h => hl (h ▸ hq)
      exact (hl_prime.coprime_iff_not_dvd).2 (fun h => hne (hq_prime.eq_one_or_self_of_dvd l h |>.resolve_left hl_prime.ne_one))
    have hm_eq : ∏ q ∈ insert l Q, q = l * mQ := Finset.prod_insert hl
    let e := ZMod.chineseRemainder hcop
    have hcard_eq :
        (Finset.univ.filter (fun σ : ZMod (l * mQ) =>
          (b : ZMod (l * mQ)) * σ ^ 2 = (a : ZMod (l * mQ)) * (N : ZMod (l * mQ)))).card
        = (Finset.univ.filter (fun σ : ZMod l =>
            (b : ZMod l) * σ ^ 2 = (a : ZMod l) * (N : ZMod l))).card
          * (Finset.univ.filter (fun σ : ZMod mQ =>
            (b : ZMod mQ) * σ ^ 2 = (a : ZMod mQ) * (N : ZMod mQ))).card := by
      rw [← Finset.card_product]
      apply Finset.card_bij (fun σ _ => e σ)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq := congr_arg e hσ
        simp only [map_mul, map_pow, map_intCast] at heq
        exact ⟨congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩
      · intro σ₁ _ σ₂ _ h
        exact e.injective h
      · intro xy hxy
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        refine ⟨e.symm xy, ?_, e.apply_symm_apply xy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply e.injective
        simp only [map_mul, map_pow, map_intCast, e.apply_symm_apply]
        exact Prod.ext hxy.1 hxy.2
    dsimp only
    rw [card_quad_cong_congr hm_eq a b N, hcard_eq]
    have hih := ih hQ hNQ
    dsimp only at hih
    set DQ : Finset ℕ := Q.filter (fun q : ℕ => (q : ℤ) ∣ a)
    have hDQ_le : DQ.card ≤ Q.card := Finset.card_filter_le _ _
    by_cases hla : (l : ℤ) ∣ a
    · have hD_eq : (insert l Q).filter (fun q : ℕ => (q : ℤ) ∣ a) = insert l DQ := by
        simp [DQ, Finset.filter_insert, hla]
      have hl_not_DQ : l ∉ DQ := fun h => hl (Finset.mem_filter.1 h).1
      rw [hD_eq, Finset.card_insert_of_notMem hl, Finset.card_insert_of_notMem hl_not_DQ,
          Finset.prod_insert hl_not_DQ]
      have hsub_eq : Q.card + 1 - (DQ.card + 1) = Q.card - DQ.card := by omega
      rw [hsub_eq]
      have hloc : (Finset.univ.filter (fun σ : ZMod l =>
          (b : ZMod l) * σ ^ 2 = (a : ZMod l) * (N : ZMod l))).card ≤ l := by
        calc _ ≤ (Finset.univ : Finset (ZMod l)).card := Finset.card_filter_le _ _
          _ = l := ZMod.card l
      calc _ ≤ l * (2 ^ (Q.card - DQ.card) * ∏ q ∈ DQ, q) := Nat.mul_le_mul hloc hih
        _ = 2 ^ (Q.card - DQ.card) * (l * ∏ q ∈ DQ, q) := by ring
    · have hD_eq : (insert l Q).filter (fun q : ℕ => (q : ℤ) ∣ a) = DQ := by
        simp [DQ, Finset.filter_insert, hla]
      rw [hD_eq, Finset.card_insert_of_notMem hl]
      have hsub_eq : Q.card + 1 - DQ.card = (Q.card - DQ.card) + 1 := by omega
      rw [hsub_eq, pow_succ]
      have ha_ne : (a : ZMod l) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hN_ne : (N : ZMod l) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hN l (Finset.mem_insert_self l Q)
      have haN_ne : (a : ZMod l) * (N : ZMod l) ≠ 0 := mul_ne_zero ha_ne hN_ne
      have hloc : (Finset.univ.filter (fun σ : ZMod l =>
          (b : ZMod l) * σ ^ 2 = (a : ZMod l) * (N : ZMod l))).card ≤ 2 := by
        by_cases hb0 : (b : ZMod l) = 0
        · have hempty : Finset.univ.filter (fun σ : ZMod l =>
              (b : ZMod l) * σ ^ 2 = (a : ZMod l) * (N : ZMod l)) = ∅ := by
            ext σ
            simp [hb0, haN_ne.symm]
          rw [hempty]; simp
        · exact card_quad_cong_prime_le_two hb0
      calc _ ≤ 2 * (2 ^ (Q.card - DQ.card) * ∏ q ∈ DQ, q) := Nat.mul_le_mul hloc hih
        _ = 2 ^ (Q.card - DQ.card) * 2 * ∏ q ∈ DQ, q := by ring

/-- Exact slab trace deviation bound for the ordinary Harvey–Hittmeir lattice:
for `p = x*(1+t)` with `0 ≤ t < 1/m₀`, `|a| ≤ 2*x*√(z/N)` and `|b*x^2 - a*N| ≤ 2*x*√(N*z)/m₀`,
the trace deviation `|(a*N/p + b*p) - (a*N/x + b*x)|` is at most `4 * m^2 * √N / z^(3/2)`
where `z = m * m₀`. -/
theorem slab_trace_width_bound {N x m m₀ z a b t : ℝ}
    (hN : 0 < N) (hx : 0 < x) (hm : 0 < m) (hm₀ : 0 < m₀) (hz : z = m * m₀)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / m₀)
    (ha : |a| ≤ 2 * x * Real.sqrt (z / N))
    (hb : |b * x ^ 2 - a * N| ≤ 2 * x * Real.sqrt (N * z) / m₀) :
    |(a * N / (x * (1 + t)) + b * (x * (1 + t))) - (a * N / x + b * x)|
      ≤ 4 * m ^ 2 * Real.sqrt N / (z * Real.sqrt z) := by
  have hz_pos : 0 < z := by rw [hz]; exact mul_pos hm hm₀
  have h1t : 1 ≤ 1 + t := by linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hident :
      (a * N / (x * (1 + t)) + b * (x * (1 + t))) - (a * N / x + b * x)
      = t * ((b * x ^ 2 - a * N) / x) + (a * N / x) * (t ^ 2 / (1 + t)) := by
    field_simp [hx.ne', h1t_pos.ne']
    ring
  rw [hident]
  have htri : |t * ((b * x ^ 2 - a * N) / x) + (a * N / x) * (t ^ 2 / (1 + t))|
      ≤ |t * ((b * x ^ 2 - a * N) / x)| + |(a * N / x) * (t ^ 2 / (1 + t))| := abs_add_le _ _
  have hterm1 : |t * ((b * x ^ 2 - a * N) / x)| ≤ 2 * Real.sqrt (N * z) / m₀ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg ht0, abs_of_pos hx]
    have hdiv : |b * x ^ 2 - a * N| / x ≤ 2 * Real.sqrt (N * z) / m₀ := by
      rw [div_le_iff₀ hx]
      calc |b * x ^ 2 - a * N| ≤ 2 * x * Real.sqrt (N * z) / m₀ := hb
        _ = 2 * Real.sqrt (N * z) / m₀ * x := by ring
    calc t * (|b * x ^ 2 - a * N| / x)
        ≤ (1 / m₀) * (2 * Real.sqrt (N * z) / m₀) :=
          mul_le_mul ht1 hdiv (div_nonneg (abs_nonneg _) hx.le) (by positivity)
      _ = 2 * Real.sqrt (N * z) / m₀ ^ 2 := by ring
  have hterm2 : |(a * N / x) * (t ^ 2 / (1 + t))| ≤ 2 * Real.sqrt (N * z) / m₀ ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hN, abs_of_pos hx, abs_div,
        abs_of_nonneg (sq_nonneg t), abs_of_pos h1t_pos]
    have haN : |a| * N / x ≤ 2 * Real.sqrt (N * z) := by
      have hsq : Real.sqrt (z / N) * N = Real.sqrt (N * z) := by
        rw [Real.sqrt_div hz_pos.le, Real.sqrt_mul hN.le]
        have hsqrtN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
        field_simp [hsqrtN]
        rw [Real.sq_sqrt hN.le]
      rw [div_le_iff₀ hx]
      calc |a| * N ≤ (2 * x * Real.sqrt (z / N)) * N := mul_le_mul_of_nonneg_right ha hN.le
        _ = 2 * (Real.sqrt (z / N) * N) * x := by ring
        _ = 2 * Real.sqrt (N * z) * x := by rw [hsq]
    have ht2 : t ^ 2 / (1 + t) ≤ 1 / m₀ ^ 2 := by
      calc t ^ 2 / (1 + t) ≤ t ^ 2 / 1 := by
            exact div_le_div_of_nonneg_left (sq_nonneg t) zero_lt_one h1t
        _ = t ^ 2 := div_one _
        _ ≤ (1 / m₀) ^ 2 := by nlinarith [ht0, ht1]
        _ = 1 / m₀ ^ 2 := by ring
    calc (|a| * N / x) * (t ^ 2 / (1 + t))
        ≤ (2 * Real.sqrt (N * z)) * (1 / m₀ ^ 2) :=
          mul_le_mul haN ht2 (by positivity) (by positivity)
      _ = 2 * Real.sqrt (N * z) / m₀ ^ 2 := by ring
  have hsum : 4 * Real.sqrt (N * z) / m₀ ^ 2 = 4 * m ^ 2 * Real.sqrt N / (z * Real.sqrt z) := by
    rw [Real.sqrt_mul hN.le]
    have hsqrtz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.2 hz_pos).ne'
    have hm0_eq : m₀ = z / m := by rw [hz]; field_simp [hm.ne']
    rw [hm0_eq]
    field_simp [hm.ne', hz_pos.ne', hsqrtz]
    rw [Real.sq_sqrt hz_pos.le]
  have h22 : 2 * Real.sqrt (N * z) / m₀ ^ 2 + 2 * Real.sqrt (N * z) / m₀ ^ 2
      = 4 * Real.sqrt (N * z) / m₀ ^ 2 := by ring
  linarith

/-- Above the ordinary threshold `x > 2 * √(N / z)`, the degenerate vector `(0, b)` with
`m ∣ b` and `b ≠ 0` violates the Gauss second-coordinate bound, forcing `a ≠ 0`. -/
theorem nonzero_a_above_threshold {N x m m₀ z b : ℝ}
    (hN : 0 < N) (hx : 0 < x) (hm : 0 < m) (hm₀ : 0 < m₀) (hz : z = m * m₀)
    (hx_gt : 2 * Real.sqrt (N / z) < x)
    (hb_ge : m ≤ |b|) :
    2 * x * Real.sqrt (N * z) / m₀ < |b * x ^ 2| := by
  have hz_pos : 0 < z := by rw [hz]; exact mul_pos hm hm₀
  have h1 : 2 * Real.sqrt (N * z) < z * x := by
    have hmul := mul_lt_mul_of_pos_left hx_gt hz_pos
    have hsqrt : z * Real.sqrt (N / z) = Real.sqrt (N * z) := by
      rw [Real.sqrt_div hN.le, Real.sqrt_mul hN.le]
      have hsz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.2 hz_pos).ne'
      field_simp [hsz]
      rw [Real.sq_sqrt hz_pos.le]
    linarith
  have h2 : 2 * x * Real.sqrt (N * z) < z * x ^ 2 := by
    calc 2 * x * Real.sqrt (N * z) = x * (2 * Real.sqrt (N * z)) := by ring
      _ < x * (z * x) := mul_lt_mul_of_pos_left h1 hx
      _ = z * x ^ 2 := by ring
  have h3 : 2 * x * Real.sqrt (N * z) / m₀ < m * x ^ 2 := by
    rw [div_lt_iff₀ hm₀]
    calc 2 * x * Real.sqrt (N * z) < z * x ^ 2 := h2
      _ = m * x ^ 2 * m₀ := by rw [hz]; ring
  have h4 : m * x ^ 2 ≤ |b * x ^ 2| := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hx)]
    exact mul_le_mul_of_nonneg_right hb_ge (sq_nonneg x)
  exact lt_of_lt_of_le h3 h4

/-! ## Section 5: Translated Integer Starts and Exact-Trace Collision Soundness -/

/-- Exact integer-start and shifted-index representation:
given `m ≥ 1`, an integer trace `s ∈ [D, D']` congruent to `v` modulo `m^2`, set
`s₀ = D - ((D - v) % m^2)`. Then `s = s₀ + m^2 * k` for a unique integer `k` with
`0 ≤ k ≤ (D' - s₀) / m^2`, and for any shift `0 ≤ c < m` and uniform bound `K > k`,
setting `start = s₀ - m^2 * c` and `j = k + c` satisfies `start + m^2 * j = s`
and `0 ≤ j < K + m`. -/
theorem translated_start_representation {m D D' v s c K : ℤ}
    (hm : 1 ≤ m) (hDs : D ≤ s) (hsD' : s ≤ D') (hdvd : m ^ 2 ∣ (s - v))
    (hc0 : 0 ≤ c) (hcm : c < m) :
    let m2 : ℤ := m ^ 2
    let s₀ : ℤ := D - (D - v) % m2
    s₀ ≤ D ∧ D < s₀ + m2 ∧ m2 ∣ (s - s₀) ∧
    ∃ k : ℤ,
      s = s₀ + m2 * k ∧
      0 ≤ k ∧
      k ≤ (D' - s₀) / m2 ∧
      (∀ k' : ℤ, s = s₀ + m2 * k' → k' = k) ∧
      (k < K →
        let start := s₀ - m2 * c
        let j := k + c
        start + m2 * j = s ∧ 0 ≤ j ∧ j < K + m) := by
  have hm2_pos : (0 : ℤ) < m ^ 2 := by nlinarith
  have hmod0 : 0 ≤ (D - v) % m ^ 2 := Int.emod_nonneg (D - v) hm2_pos.ne'
  have hmod1 : (D - v) % m ^ 2 < m ^ 2 := Int.emod_lt_of_pos (D - v) hm2_pos
  have hs0_le : D - (D - v) % m ^ 2 ≤ D := by linarith
  have hD_lt : D < D - (D - v) % m ^ 2 + m ^ 2 := by linarith
  have hs0_dvd : m ^ 2 ∣ (D - (D - v) % m ^ 2 - v) := by
    have hdiv : (D - v) % m ^ 2 + m ^ 2 * ((D - v) / m ^ 2) = D - v :=
      Int.emod_add_mul_ediv (D - v) (m ^ 2)
    refine ⟨(D - v) / m ^ 2, ?_⟩
    linarith
  have hs_sub_s0 : m ^ 2 ∣ (s - (D - (D - v) % m ^ 2)) := by
    have : s - (D - (D - v) % m ^ 2) = (s - v) - (D - (D - v) % m ^ 2 - v) := by ring
    rw [this]
    exact dvd_sub hdvd hs0_dvd
  refine ⟨hs0_le, hD_lt, hs_sub_s0, ?_⟩
  rcases hs_sub_s0 with ⟨k, hk⟩
  have hs_eq : s = (D - (D - v) % m ^ 2) + m ^ 2 * k := by linarith
  have hk0 : 0 ≤ k := by nlinarith
  have hk_le : k ≤ (D' - (D - (D - v) % m ^ 2)) / m ^ 2 := by
    rw [Int.le_ediv_iff_mul_le hm2_pos]
    nlinarith
  refine ⟨k, hs_eq, hk0, hk_le, ?_, ?_⟩
  · intro k' hk'
    have : m ^ 2 * k' = m ^ 2 * k := by linarith
    exact mul_left_cancel₀ hm2_pos.ne' this
  · intro hkK
    refine ⟨?_, by linarith, by linarith⟩
    linarith

/-- Soundness of exact-trace elimination at a whole-modulus match:
let `p` be a prime divisor of `N = p * q`, let `g ∈ (ZMod p)ˣ`, `α = g^(m^2)`, and
`v = g^(a*N + b - start)`. If `α` is injective on `J` modulo `p`, `v = α^j` for `j ∈ J`,
and `a*q + b*p = start + m^2 * j'` for some `j' ∈ J`, then `j' = j` and `p` is an exact
integer root of `b * X^2 - (start + m^2 * j) * X + a * N = 0`. -/
theorem exact_trace_unique_root {p : ℕ} [Fact p.Prime] {q m a b start j j' : ℤ}
    {J : Set ℤ} (hj : j ∈ J) (hj' : j' ∈ J)
    (g : (ZMod p)ˣ)
    (hinj : ∀ x ∈ J, ∀ y ∈ J, (g ^ (m ^ 2)) ^ x = (g ^ (m ^ 2)) ^ y → x = y)
    (hmatch : g ^ (a * ((p : ℤ) * q) + b - start) = (g ^ (m ^ 2)) ^ j)
    (htrace : a * q + b * (p : ℤ) = start + m ^ 2 * j') :
    j' = j ∧ b * (p : ℤ) ^ 2 - (start + m ^ 2 * j) * (p : ℤ) + a * ((p : ℤ) * q) = 0 := by
  have hfermat : g ^ (a * q + b * (p : ℤ)) = g ^ (a * ((p : ℤ) * q) + b) :=
    fermat_trace_zpow_eq q a b g
  have hpow_j' : g ^ (a * ((p : ℤ) * q) + b - start) = (g ^ (m ^ 2)) ^ j' := by
    rw [sub_eq_add_neg, zpow_add, ← hfermat, ← zpow_add, ← sub_eq_add_neg]
    have hexp : a * q + b * (p : ℤ) - start = m ^ 2 * j' := by linarith
    rw [hexp, zpow_mul]
  have hjj : j' = j := hinj j' hj' j hj (hpow_j'.symm.trans hmatch)
  refine ⟨hjj, ?_⟩
  rw [hjj] at htrace
  nlinarith

end DeterministicFactoring
