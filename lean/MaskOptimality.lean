import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace DeterministicFactoring

/-!
# Mask Optimality, Quadratic Character Overlap, and Exponent Tradeoffs
Machine-checked in Lean 4 (v4.35.0) with Mathlib.

Covers:
1. Exact quadratic character shift sum over `ZMod l` (`∑ x, χ(x) * χ(x + τ) = -1`).
2. Exact one-translation union-mask lower bound (`|⋃ B_s| ≥ ∏ u_i`) by induction.
3. Exact Gibbs/KL proof of the covering-radius entropy tradeoff:
   `H(δ) - k * δ * ln 2 ≤ ln(1 + 2^(-k))` with equality at `δ = 1 / (1 + 2^k)`.
4. Exact boundary optimality over intermediate mask densities `ρ ∈ [1/2, 3/4]` for `k ≥ 1`:
   `H(δ) - ln(2ρ) + k*δ*ln(2ρ - 1/2) ≤ max(ln(4/3), ln(1 + 2^(-k)))`.
5. Sharp regime comparisons:
   - Ordinary region (`k = 3/2`): `ln(1 + 2^(-3/2)) > ln(4/3)` and
     `(2/25) * ln(1 + 2^(-3/2)) > (21/5) * (ln(4/3) / 50)` (> 4.2x Stănică's constant).
   - Transition curvature (`k = 2`): `ln(4/3) > ln(1 + 2^(-2)) = ln(5/4)` and
     `ln(4/3) / 25 = 2 * (ln(4/3) / 50)` (2x Stănică's constant).
-/

/-! ## Section 1: Quadratic Character Shift Sum -/

/-- For any odd prime `l` and nonzero `τ : ZMod l`,
`∑ x : ZMod l, quadraticChar (ZMod l) x * quadraticChar (ZMod l) (x + τ) = -1`. -/
theorem quadratic_char_shift_sum {l : ℕ} [Fact l.Prime] (hl2 : l ≠ 2)
    {τ : ZMod l} (hτ : τ ≠ 0) :
    (∑ x : ZMod l, quadraticChar (ZMod l) x * quadraticChar (ZMod l) (x + τ)) = -1 := by
  classical
  have hchar : ringChar (ZMod l) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hl2
  -- Split off x = 0, where quadraticChar 0 = 0
  have hzero : (∑ x : ZMod l, quadraticChar (ZMod l) x * quadraticChar (ZMod l) (x + τ))
      = ∑ x ∈ Finset.univ.erase (0 : ZMod l),
          quadraticChar (ZMod l) x * quadraticChar (ZMod l) (x + τ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod l))]
    simp
  rw [hzero]
  -- For x ≠ 0, χ(x) * χ(x + τ) = χ(1 + τ * x⁻¹)
  have hterm : ∀ x ∈ Finset.univ.erase (0 : ZMod l),
      quadraticChar (ZMod l) x * quadraticChar (ZMod l) (x + τ)
        = quadraticChar (ZMod l) (1 + τ * x⁻¹) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.1 hx).1
    have hinv : quadraticChar (ZMod l) x = quadraticChar (ZMod l) (x⁻¹) := by
      have hsq : quadraticChar (ZMod l) x * quadraticChar (ZMod l) x = 1 := by
        rw [← sq]
        exact quadraticChar_sq_one hx0
      have hmul : quadraticChar (ZMod l) x * quadraticChar (ZMod l) (x⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have hne : quadraticChar (ZMod l) x ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hsq; norm_num at hsq
      exact mul_left_cancel₀ hne (hsq.trans hmul.symm)
    rw [hinv, ← map_mul]
    congr 1
    field_simp [hx0]
  rw [Finset.sum_congr rfl hterm]
  -- Bijection x ↦ 1 + τ * x⁻¹ from univ.erase 0 to univ.erase 1
  have hbij : (∑ x ∈ Finset.univ.erase (0 : ZMod l), quadraticChar (ZMod l) (1 + τ * x⁻¹))
      = ∑ y ∈ Finset.univ.erase (1 : ZMod l), quadraticChar (ZMod l) y := by
    apply Finset.sum_bij (fun x _ => 1 + τ * x⁻¹)
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.1 hx).1
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h1
      have hprod : τ * x⁻¹ = 0 := by linear_combination h1
      rcases mul_eq_zero.1 hprod with h | h
      · exact hτ h
      · exact inv_ne_zero hx0 h
    · intro x₁ hx₁ x₂ hx₂ heq
      have hprod : τ * x₁⁻¹ = τ * x₂⁻¹ := by linear_combination heq
      have hinv_eq : x₁⁻¹ = x₂⁻¹ := mul_left_cancel₀ hτ hprod
      exact inv_injective hinv_eq
    · intro y hy
      have hy1 : y ≠ 1 := (Finset.mem_erase.1 hy).1
      have hy_sub : y - 1 ≠ 0 := sub_ne_zero.2 hy1
      refine ⟨τ * (y - 1)⁻¹, ?_, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨mul_ne_zero hτ (inv_ne_zero hy_sub), Finset.mem_univ _⟩
      · field_simp [hτ, hy_sub]
        ring
    · intro _ _; rfl
  rw [hbij]
  have hsum_all : (∑ y : ZMod l, quadraticChar (ZMod l) y) = 0 :=
    quadraticChar_sum_zero hchar
  have hsplit := Finset.add_sum_erase Finset.univ (fun y : ZMod l => quadraticChar (ZMod l) y)
    (Finset.mem_univ (1 : ZMod l))
  rw [hsum_all, map_one] at hsplit
  linarith

/-! ## Section 2: Exact One-Translation Union-Mask Lower Bound -/

/-- Single-coordinate fiber inequality: if `S₀, S₁ ⊆ X × Y` have projections `P₀, P₁ ⊆ X`,
every fiber of `S₀` over `P₀` has size `≥ k`, every fiber of `S₁` over `P₁` has size `≥ k`,
every combined fiber over `P₀ ∩ P₁` has size `≥ u` (with `k ≤ u ≤ 2k`), and `M ≤ P₀.card`,
`M ≤ P₁.card`, then `u * M ≤ (S₀ ∪ S₁).card`. -/
theorem union_step_lower_bound {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S₀ S₁ : Finset (X × Y)) {k u M : ℕ}
    (hu2k : u ≤ 2 * k)
    (hfib0 : ∀ x ∈ S₀.image Prod.fst, k ≤ (S₀.filter (fun p => p.1 = x)).card)
    (hfib1 : ∀ x ∈ S₁.image Prod.fst, k ≤ (S₁.filter (fun p => p.1 = x)).card)
    (hfib_both : ∀ x ∈ S₀.image Prod.fst ∩ S₁.image Prod.fst,
      u ≤ ((S₀ ∪ S₁).filter (fun p => p.1 = x)).card)
    (hM0 : M ≤ (S₀.image Prod.fst).card)
    (hM1 : M ≤ (S₁.image Prod.fst).card) :
    u * M ≤ (S₀ ∪ S₁).card := by
  set P₀ := S₀.image Prod.fst
  set P₁ := S₁.image Prod.fst
  set U := S₀ ∪ S₁
  have hPU : U.image Prod.fst = P₀ ∪ P₁ := Finset.image_union _ _
  -- Partition U by its first coordinate
  have hU_card : U.card = ∑ x ∈ P₀ ∪ P₁, (U.filter (fun p => p.1 = x)).card := by
    rw [← hPU]
    exact Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
  -- Partition P₀ ∪ P₁ into (P₀ \ P₁), (P₁ \ P₀), and (P₀ ∩ P₁)
  have hpart : P₀ ∪ P₁ = (P₀ \ P₁) ∪ ((P₁ \ P₀) ∪ (P₀ ∩ P₁)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj1 : Disjoint (P₀ \ P₁) ((P₁ \ P₀) ∪ (P₀ ∩ P₁)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hx1 hx2
    tauto
  have hdisj2 : Disjoint (P₁ \ P₀) (P₀ ∩ P₁) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx1 hx2
    tauto
  rw [hU_card, hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hs1 : k * (P₀ \ P₁).card ≤ ∑ x ∈ P₀ \ P₁, (U.filter (fun p => p.1 = x)).card := by
    calc k * (P₀ \ P₁).card = ∑ _x ∈ P₀ \ P₁, k := by simp [mul_comm]
      _ ≤ ∑ x ∈ P₀ \ P₁, (U.filter (fun p => p.1 = x)).card := by
          apply Finset.sum_le_sum
          intro x hx
          have hx0 : x ∈ P₀ := (Finset.mem_sdiff.1 hx).1
          exact le_trans (hfib0 x hx0)
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
  have hs2 : k * (P₁ \ P₀).card ≤ ∑ x ∈ P₁ \ P₀, (U.filter (fun p => p.1 = x)).card := by
    calc k * (P₁ \ P₀).card = ∑ _x ∈ P₁ \ P₀, k := by simp [mul_comm]
      _ ≤ ∑ x ∈ P₁ \ P₀, (U.filter (fun p => p.1 = x)).card := by
          apply Finset.sum_le_sum
          intro x hx
          have hx1 : x ∈ P₁ := (Finset.mem_sdiff.1 hx).1
          exact le_trans (hfib1 x hx1)
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right))
  have hs3 : u * (P₀ ∩ P₁).card ≤ ∑ x ∈ P₀ ∩ P₁, (U.filter (fun p => p.1 = x)).card := by
    calc u * (P₀ ∩ P₁).card = ∑ _x ∈ P₀ ∩ P₁, u := by simp [mul_comm]
      _ ≤ ∑ x ∈ P₀ ∩ P₁, (U.filter (fun p => p.1 = x)).card :=
          Finset.sum_le_sum (fun x hx => hfib_both x hx)
  have hA : (P₀ \ P₁).card + (P₀ ∩ P₁).card = P₀.card := Finset.card_sdiff_add_card_inter P₀ P₁
  have hB : (P₁ \ P₀).card + (P₀ ∩ P₁).card = P₁.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter P₁ P₀
  set A := P₀.card
  set B := P₁.card
  set I := (P₀ ∩ P₁).card
  have hIA : I ≤ A := Finset.card_le_card Finset.inter_subset_left
  have hIB : I ≤ B := Finset.card_le_card Finset.inter_subset_right
  have halg : u * M ≤ k * (P₀ \ P₁).card + (k * (P₁ \ P₀).card + u * I) := by
    zify [hIA, hIB, hu2k]
    have hA' : ((P₀ \ P₁).card : ℤ) = (A : ℤ) - (I : ℤ) := by omega
    have hB' : ((P₁ \ P₀).card : ℤ) = (B : ℤ) - (I : ℤ) := by omega
    rw [hA', hB']
    by_cases hAB : A ≤ B
    · nlinarith [hu2k]
    · nlinarith [hu2k]
  exact le_trans halg (Nat.add_le_add hs1 (Nat.add_le_add hs2 hs3))

/-- Full `r`-coordinate induction: if a family of translated sign boxes over an `r`-fold
product of finite abelian groups has local sign-set sizes `k_i` and minimal two-sign
union sizes `u_i` (`k_i ≤ u_i ≤ 2 k_i`), then ANY union covering all `2^r` translated
boxes has cardinality at least `∏ i, u_i`. -/
theorem one_translation_union_lower_bound :
    ∀ {r : ℕ} (G : Fin r → Type*) [∀ i, DecidableEq (G i)] [∀ i, AddCommGroup (G i)]
      (S : ∀ i, Bool → Finset (G i)) (k u : Fin r → ℕ),
      (∀ i, u i ≤ 2 * k i) →
      (∀ i b, k i ≤ (S i b).card) →
      (∀ i (t₀ t₁ : G i),
        u i ≤ ((S i false).image (· + t₀) ∪ (S i true).image (· + t₁)).card) →
      ∀ (shift : (Fin r → Bool) → (∀ i, G i))
        (U : Finset (∀ i, G i)),
      (∀ (σ : Fin r → Bool) (x : ∀ i, G i),
        (∀ i, x i ∈ S i (σ i)) → (fun i => x i + shift σ i) ∈ U) →
      (∏ i : Fin r, u i) ≤ U.card := by
  intro r
  induction r with
  | zero =>
    intro G _ _ S k u _ _ _ shift U hcov
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hmem : (fun i : Fin 0 => Fin.elim0 i) ∈ U := by
      have := hcov (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      convert this using 1
    exact Finset.one_le_card.2 ⟨_, hmem⟩
  | succ r ih =>
    intro G _ _ S k u hu2k hk hu shift U hcov
    classical
    -- Split `∀ i : Fin (r+1), G i` into `(∀ i : Fin r, G i.castSucc) × G (Fin.last r)`
    let e : (∀ i : Fin (r + 1), G i) ≃ (∀ i : Fin r, G i.castSucc) × G (Fin.last r) :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last r))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        right_inv := fun p => by
          ext
          · simp
          · simp }
    -- Define the sub-unions S₀ (last sign = false) and S₁ (last sign = true)
    let box (σ : Fin (r + 1) → Bool) : Finset ((∀ i : Fin r, G i.castSucc) × G (Fin.last r)) :=
      (Fintype.piFinset (fun i : Fin r => S i.castSucc (σ i.castSucc))).image
        (fun x => fun i => x i + shift σ i.castSucc)
      ×ˢ (S (Fin.last r) (σ (Fin.last r))).image (· + shift σ (Fin.last r))
    let S₀ := (Finset.univ.filter (fun σ : Fin (r + 1) → Bool => σ (Fin.last r) = false)).biUnion box
    let S₁ := (Finset.univ.filter (fun σ : Fin (r + 1) → Bool => σ (Fin.last r) = true)).biUnion box
    have hsub : S₀ ∪ S₁ ⊆ U.image e := by
      intro p hp
      have hbox : ∃ σ, p ∈ box σ := by
        rcases Finset.mem_union.1 hp with h | h
        · rcases Finset.mem_biUnion.1 h with ⟨σ, _, hσ⟩; exact ⟨σ, hσ⟩
        · rcases Finset.mem_biUnion.1 h with ⟨σ, _, hσ⟩; exact ⟨σ, hσ⟩
      rcases hbox with ⟨σ, hpσ⟩
      simp only [box, Finset.mem_product, Finset.mem_image, Fintype.mem_piFinset] at hpσ
      rcases hpσ with ⟨⟨x₁, hx₁, hx₁eq⟩, ⟨x₂, hx₂, hx₂eq⟩⟩
      refine Finset.mem_image.2 ⟨Fin.snoc (fun i => x₁ i + shift σ i.castSucc) (x₂ + shift σ (Fin.last r)), ?_, ?_⟩
      · have hx_all : ∀ i : Fin (r + 1), Fin.snoc x₁ x₂ i ∈ S i (σ i) := by
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa using hx₂
          · simpa using hx₁ j
        have hmem := hcov σ (Fin.snoc x₁ x₂) hx_all
        convert hmem using 1
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
      · ext
        · simp [e, hx₁eq]
        · simp [e, hx₂eq]
    -- Each fiber over P₀ contains a translate of S (Fin.last r) false
    have hfib0 : ∀ x ∈ S₀.image Prod.fst, k (Fin.last r) ≤ (S₀.filter (fun p => p.1 = x)).card := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨⟨x', y'⟩, hxy, hxeq⟩
      dsimp only at hxeq; subst hxeq
      rcases Finset.mem_biUnion.1 hxy with ⟨σ, hσf, hpσ⟩
      have hlast : σ (Fin.last r) = false := (Finset.mem_filter.1 hσf).2
      have hx_in : x' ∈ (Fintype.piFinset (fun i : Fin r => S i.castSucc (σ i.castSucc))).image
          (fun z => fun i => z i + shift σ i.castSucc) := (Finset.mem_product.1 hpσ).1
      have hsub_fib : ((S (Fin.last r) false).image (· + shift σ (Fin.last r))).image (fun y => (x', y))
          ⊆ S₀.filter (fun p => p.1 = x') := by
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨y, hy, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.2 ⟨σ, hσf, ?_⟩, rfl⟩
        exact Finset.mem_product.2 ⟨hx_in, by rwa [hlast]⟩
      calc k (Fin.last r) ≤ (S (Fin.last r) false).card := hk (Fin.last r) false
        _ = ((S (Fin.last r) false).image (· + shift σ (Fin.last r))).card := by
            rw [Finset.card_image_of_injective _ (add_left_injective _)]
        _ = (((S (Fin.last r) false).image (· + shift σ (Fin.last r))).image (fun y => (x', y))).card := by
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
        _ ≤ (S₀.filter (fun p => p.1 = x')).card := Finset.card_le_card hsub_fib
    have hfib1 : ∀ x ∈ S₁.image Prod.fst, k (Fin.last r) ≤ (S₁.filter (fun p => p.1 = x)).card := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨⟨x', y'⟩, hxy, hxeq⟩
      dsimp only at hxeq; subst hxeq
      rcases Finset.mem_biUnion.1 hxy with ⟨σ, hσf, hpσ⟩
      have hlast : σ (Fin.last r) = true := (Finset.mem_filter.1 hσf).2
      have hx_in : x' ∈ (Fintype.piFinset (fun i : Fin r => S i.castSucc (σ i.castSucc))).image
          (fun z => fun i => z i + shift σ i.castSucc) := (Finset.mem_product.1 hpσ).1
      have hsub_fib : ((S (Fin.last r) true).image (· + shift σ (Fin.last r))).image (fun y => (x', y))
          ⊆ S₁.filter (fun p => p.1 = x') := by
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨y, hy, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.2 ⟨σ, hσf, ?_⟩, rfl⟩
        exact Finset.mem_product.2 ⟨hx_in, by rwa [hlast]⟩
      calc k (Fin.last r) ≤ (S (Fin.last r) true).card := hk (Fin.last r) true
        _ = ((S (Fin.last r) true).image (· + shift σ (Fin.last r))).card := by
            rw [Finset.card_image_of_injective _ (add_left_injective _)]
        _ = (((S (Fin.last r) true).image (· + shift σ (Fin.last r))).image (fun y => (x', y))).card := by
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
        _ ≤ (S₁.filter (fun p => p.1 = x')).card := Finset.card_le_card hsub_fib
    have hfib_both : ∀ x ∈ S₀.image Prod.fst ∩ S₁.image Prod.fst,
        u (Fin.last r) ≤ ((S₀ ∪ S₁).filter (fun p => p.1 = x)).card := by
      intro x hx
      rcases Finset.mem_inter.1 hx with ⟨hx0, hx1⟩
      rcases Finset.mem_image.1 hx0 with ⟨⟨x0, y0⟩, hxy0, hxeq0⟩
      dsimp only at hxeq0; subst hxeq0
      rcases Finset.mem_biUnion.1 hxy0 with ⟨σ₀, hσ₀f, hpσ₀⟩
      have hlast0 : σ₀ (Fin.last r) = false := (Finset.mem_filter.1 hσ₀f).2
      have hx_in0 := (Finset.mem_product.1 hpσ₀).1
      rcases Finset.mem_image.1 hx1 with ⟨⟨x1, y1⟩, hxy1, hxeq1⟩
      dsimp only at hxeq1; subst hxeq1
      rcases Finset.mem_biUnion.1 hxy1 with ⟨σ₁, hσ₁f, hpσ₁⟩
      have hlast1 : σ₁ (Fin.last r) = true := (Finset.mem_filter.1 hσ₁f).2
      have hx_in1 := (Finset.mem_product.1 hpσ₁).1
      set T := (S (Fin.last r) false).image (· + shift σ₀ (Fin.last r))
               ∪ (S (Fin.last r) true).image (· + shift σ₁ (Fin.last r))
      have hsub_fib : T.image (fun y => (x1, y)) ⊆ (S₀ ∪ S₁).filter (fun p => p.1 = x1) := by
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨y, hy, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨?_, rfl⟩
        rcases Finset.mem_union.1 hy with hy0 | hy1
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨σ₀, hσ₀f, Finset.mem_product.2 ⟨hx_in0, by rwa [hlast0]⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨σ₁, hσ₁f, Finset.mem_product.2 ⟨hx_in1, by rwa [hlast1]⟩⟩)
      calc u (Fin.last r) ≤ T.card := hu (Fin.last r) (shift σ₀ (Fin.last r)) (shift σ₁ (Fin.last r))
        _ = (T.image (fun y => (x1, y))).card := by
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
        _ ≤ ((S₀ ∪ S₁).filter (fun p => p.1 = x1)).card := Finset.card_le_card hsub_fib
    -- Handle degenerate case k (Fin.last r) = 0 (forces u (Fin.last r) = 0)
    by_cases hk0 : k (Fin.last r) = 0
    · have hu0 : u (Fin.last r) = 0 := by have := hu2k (Fin.last r); omega
      rw [Fin.prod_univ_castSucc, hu0, mul_zero]
      exact Nat.zero_le _
    have hk_pos : 0 < k (Fin.last r) := Nat.pos_of_ne_zero hk0
    have hne_false : (S (Fin.last r) false).Nonempty :=
      Finset.card_pos.1 (lt_of_lt_of_le hk_pos (hk (Fin.last r) false))
    have hne_true : (S (Fin.last r) true).Nonempty :=
      Finset.card_pos.1 (lt_of_lt_of_le hk_pos (hk (Fin.last r) true))
    rcases hne_false with ⟨y₀, hy₀⟩
    rcases hne_true with ⟨y₁, hy₁⟩
    -- Apply induction hypothesis to P₀ = S₀.image Prod.fst
    have hM0 : (∏ i : Fin r, u i.castSucc) ≤ (S₀.image Prod.fst).card := by
      apply ih (fun i => G i.castSucc) (fun i b => S i.castSucc b)
        (fun i => k i.castSucc) (fun i => u i.castSucc)
        (fun i => hu2k i.castSucc)
        (fun i b => hk i.castSucc b) (fun i t₀ t₁ => hu i.castSucc t₀ t₁)
        (fun σ' i => shift (Fin.snoc σ' false) i.castSucc)
      intro σ' x' hx'
      let σ : Fin (r + 1) → Bool := Fin.snoc σ' false
      have hσ_last : σ (Fin.last r) = false := by simp [σ]
      have hσ_cast : ∀ i : Fin r, σ i.castSucc = σ' i := fun i => by simp [σ]
      refine Finset.mem_image.2 ⟨(fun i => x' i + shift σ i.castSucc, y₀ + shift σ (Fin.last r)), ?_, rfl⟩
      refine Finset.mem_biUnion.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ_last⟩, ?_⟩
      refine Finset.mem_product.2 ⟨?_, ?_⟩
      · refine Finset.mem_image.2 ⟨x', ?_, rfl⟩
        rw [Fintype.mem_piFinset]
        intro i
        rw [hσ_cast i]
        exact hx' i
      · refine Finset.mem_image.2 ⟨y₀, ?_, rfl⟩
        rwa [hσ_last]
    -- Apply induction hypothesis to P₁ = S₁.image Prod.fst
    have hM1 : (∏ i : Fin r, u i.castSucc) ≤ (S₁.image Prod.fst).card := by
      apply ih (fun i => G i.castSucc) (fun i b => S i.castSucc b)
        (fun i => k i.castSucc) (fun i => u i.castSucc)
        (fun i => hu2k i.castSucc)
        (fun i b => hk i.castSucc b) (fun i t₀ t₁ => hu i.castSucc t₀ t₁)
        (fun σ' i => shift (Fin.snoc σ' true) i.castSucc)
      intro σ' x' hx'
      let σ : Fin (r + 1) → Bool := Fin.snoc σ' true
      have hσ_last : σ (Fin.last r) = true := by simp [σ]
      have hσ_cast : ∀ i : Fin r, σ i.castSucc = σ' i := fun i => by simp [σ]
      refine Finset.mem_image.2 ⟨(fun i => x' i + shift σ i.castSucc, y₁ + shift σ (Fin.last r)), ?_, rfl⟩
      refine Finset.mem_biUnion.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ_last⟩, ?_⟩
      refine Finset.mem_product.2 ⟨?_, ?_⟩
      · refine Finset.mem_image.2 ⟨x', ?_, rfl⟩
        rw [Fintype.mem_piFinset]
        intro i
        rw [hσ_cast i]
        exact hx' i
      · refine Finset.mem_image.2 ⟨y₁, ?_, rfl⟩
        rwa [hσ_last]
    have hstep := union_step_lower_bound S₀ S₁ (hu2k (Fin.last r))
      hfib0 hfib1 hfib_both hM0 hM1
    calc (∏ i : Fin (r + 1), u i)
        = (∏ i : Fin r, u i.castSucc) * u (Fin.last r) := Fin.prod_univ_castSucc u
      _ = u (Fin.last r) * (∏ i : Fin r, u i.castSucc) := mul_comm _ _
      _ ≤ (S₀ ∪ S₁).card := hstep
      _ ≤ (U.image e).card := Finset.card_le_card hsub
      _ = U.card := Finset.card_image_of_injective _ e.injective

/-! ## Section 3: Entropy Covering-Radius Tradeoff & Density Convexity -/

/-- Natural-log binary entropy `H(d) = -d ln d - (1 - d) ln(1 - d)`. -/
noncomputable def binEntropy (d : ℝ) : ℝ :=
  -d * Real.log d - (1 - d) * Real.log (1 - d)

/-- Exact Gibbs / KL-divergence upper bound: for every `k : ℝ` and `d ∈ (0, 1)`,
`H(d) - k * d * ln 2 ≤ ln(1 + 2^(-k))`. -/
theorem entropy_tradeoff_le (k d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    binEntropy d - k * d * Real.log 2 ≤ Real.log (1 + (2 : ℝ) ^ (-k)) := by
  have h1d : 0 < 1 - d := sub_pos.2 hd1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-k) := Real.rpow_pos_of_pos (by norm_num) (-k)
  have hden : 0 < 1 + (2 : ℝ) ^ (-k) := by linarith
  set p := (2 : ℝ) ^ (-k) / (1 + (2 : ℝ) ^ (-k))
  set q := 1 / (1 + (2 : ℝ) ^ (-k))
  have hp : 0 < p := div_pos h2pos hden
  have hq : 0 < q := div_pos zero_lt_one hden
  have hpq : p + q = 1 := by
    simp only [p, q]
    field_simp [hden.ne']
    ring
  have hlog1 : Real.log (p / d) ≤ p / d - 1 := Real.log_le_sub_one_of_pos (div_pos hp hd0)
  have hlog2 : Real.log (q / (1 - d)) ≤ q / (1 - d) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hq h1d)
  have hmul1 : d * Real.log (p / d) ≤ p - d := by
    have := mul_le_mul_of_nonneg_left hlog1 hd0.le
    calc d * Real.log (p / d) ≤ d * (p / d - 1) := this
      _ = p - d := by field_simp [hd0.ne']
  have hmul2 : (1 - d) * Real.log (q / (1 - d)) ≤ q - (1 - d) := by
    have := mul_le_mul_of_nonneg_left hlog2 h1d.le
    calc (1 - d) * Real.log (q / (1 - d)) ≤ (1 - d) * (q / (1 - d) - 1) := this
      _ = q - (1 - d) := by field_simp [h1d.ne']
  have hkl : d * Real.log (p / d) + (1 - d) * Real.log (q / (1 - d)) ≤ 0 := by linarith
  have hexpand : d * Real.log (p / d) + (1 - d) * Real.log (q / (1 - d))
      = binEntropy d - k * d * Real.log 2 - Real.log (1 + (2 : ℝ) ^ (-k)) := by
    unfold binEntropy
    rw [Real.log_div hp.ne' hd0.ne', Real.log_div hq.ne' h1d.ne']
    simp only [p, q]
    rw [Real.log_div h2pos.ne' hden.ne', Real.log_div one_ne_zero hden.ne',
        Real.log_one, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    ring
  linarith

/-- Equality is attained at `d = 1 / (1 + 2^k) = 2^(-k) / (1 + 2^(-k))`. -/
theorem entropy_tradeoff_eq (k : ℝ) :
    let d := (2 : ℝ) ^ (-k) / (1 + (2 : ℝ) ^ (-k))
    binEntropy d - k * d * Real.log 2 = Real.log (1 + (2 : ℝ) ^ (-k)) := by
  dsimp only
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-k) := Real.rpow_pos_of_pos (by norm_num) (-k)
  have hden : 0 < 1 + (2 : ℝ) ^ (-k) := by linarith
  have h1d : 1 - (2 : ℝ) ^ (-k) / (1 + (2 : ℝ) ^ (-k)) = 1 / (1 + (2 : ℝ) ^ (-k)) := by
    field_simp [hden.ne']
    ring
  unfold binEntropy
  rw [h1d, Real.log_div h2pos.ne' hden.ne', Real.log_div one_ne_zero hden.ne',
      Real.log_one, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  field_simp [hden.ne']
  ring

/-- Exact boundary optimality over intermediate mask densities `ρ ∈ [1/2, 3/4]` for all `k ≥ 1`:
first maximizing over `d ∈ (0, 1)` gives `ln((1 + (2ρ - 1/2)^k) / (2ρ))`, and convexity of
`x ↦ 1 + (x - 1/2)^k` on `[1, 3/2]` forces the maximum to lie at an endpoint `ρ ∈ {1/2, 3/4}`. -/
theorem intermediate_density_boundary {k ρ d : ℝ}
    (hk : 1 ≤ k) (hρ1 : (1 : ℝ) / 2 ≤ ρ) (hρ2 : ρ ≤ 3 / 4) (hd0 : 0 < d) (hd1 : d < 1) :
    binEntropy d - Real.log (2 * ρ) + k * d * Real.log (2 * ρ - 1 / 2)
      ≤ max (Real.log (4 / 3)) (Real.log (1 + (2 : ℝ) ^ (-k))) := by
  set x := 2 * ρ
  have hx1 : 1 ≤ x := by linarith
  have hx2 : x ≤ 3 / 2 := by linarith
  have hx_pos : 0 < x := by linarith
  have hxhalf_pos : 0 < x - 1 / 2 := by linarith
  -- Step 1: Gibbs bound over d ∈ (0, 1) with parameter a = (x - 1/2)^k
  set a := (x - 1 / 2) ^ k
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hxhalf_pos k
  have hden : 0 < 1 + a := by linarith
  set p := a / (1 + a)
  set q := 1 / (1 + a)
  have hp : 0 < p := div_pos ha_pos hden
  have hq : 0 < q := div_pos zero_lt_one hden
  have h1d : 0 < 1 - d := sub_pos.2 hd1
  have hpq : p + q = 1 := by simp only [p, q]; field_simp [hden.ne']; ring
  have hkl : d * Real.log (p / d) + (1 - d) * Real.log (q / (1 - d)) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hd0)) hd0.le
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq h1d)) h1d.le
    have h1' : d * (p / d - 1) = p - d := by field_simp [hd0.ne']
    have h2' : (1 - d) * (q / (1 - d) - 1) = q - (1 - d) := by field_simp [h1d.ne']
    linarith
  have hgibbs : binEntropy d + k * d * Real.log (x - 1 / 2) ≤ Real.log (1 + a) := by
    have hexp : d * Real.log (p / d) + (1 - d) * Real.log (q / (1 - d))
        = binEntropy d + k * d * Real.log (x - 1 / 2) - Real.log (1 + a) := by
      unfold binEntropy
      rw [Real.log_div hp.ne' hd0.ne', Real.log_div hq.ne' h1d.ne']
      simp only [p, q, a]
      rw [Real.log_div ha_pos.ne' hden.ne', Real.log_div one_ne_zero hden.ne',
          Real.log_one, Real.log_rpow hxhalf_pos]
      ring
    linarith
  have hstep1 : binEntropy d - Real.log x + k * d * Real.log (x - 1 / 2)
      ≤ Real.log ((1 + a) / x) := by
    rw [Real.log_div hden.ne' hx_pos.ne']
    linarith
  -- Step 2: Convexity of t ↦ t^k on [0, ∞) for k ≥ 1 applied to t = x - 1/2 ∈ [1/2, 1]
  set lam := 2 * (x - 1)
  have hlam0 : 0 ≤ lam := by linarith
  have hlam1 : lam ≤ 1 := by linarith
  have hconv_pt : x - 1 / 2 = (1 - lam) * (1 / 2 : ℝ) + lam * (1 : ℝ) := by
    simp only [lam]; ring
  have hconv_x : x = (1 - lam) * (1 : ℝ) + lam * (3 / 2 : ℝ) := by
    simp only [lam]; ring
  have hpow_conv : a ≤ (1 - lam) * ((1 / 2 : ℝ) ^ k) + lam * ((1 : ℝ) ^ k) := by
    have hcx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ k) := convexOn_rpow hk
    have hmem1 : (1 / 2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    have hmem2 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    have := hcx.2 hmem1 hmem2 (sub_nonneg.2 hlam1) hlam0 (by ring)
    simpa only [smul_eq_mul, ← hconv_pt, a] using this
  have h12k : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-k) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h12k, Real.one_rpow] at hpow_conv
  set M := max ((4 : ℝ) / 3) (1 + (2 : ℝ) ^ (-k))
  have hM1 : 1 + (2 : ℝ) ^ (-k) ≤ M := le_max_right _ _
  have hM2 : (4 : ℝ) / 3 ≤ M := le_max_left _ _
  have hnum_le : 1 + a ≤ M * x := by
    calc 1 + a ≤ 1 + ((1 - lam) * (2 : ℝ) ^ (-k) + lam * 1) := by linarith
      _ = (1 - lam) * (1 + (2 : ℝ) ^ (-k)) + lam * 2 := by ring
      _ = (1 - lam) * ((1 + (2 : ℝ) ^ (-k)) * 1) + lam * ((4 / 3 : ℝ) * (3 / 2 : ℝ)) := by ring
      _ ≤ (1 - lam) * (M * 1) + lam * (M * (3 / 2 : ℝ)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hlam1)
          · exact mul_le_mul_of_nonneg_left (by linarith) hlam0
      _ = M * ((1 - lam) * 1 + lam * (3 / 2 : ℝ)) := by ring
      _ = M * x := by rw [← hconv_x]
  have hrat_le : (1 + a) / x ≤ M := (div_le_iff₀ hx_pos).2 hnum_le
  have hlog_le : Real.log ((1 + a) / x) ≤ Real.log M :=
    Real.log_le_log (div_pos hden hx_pos) hrat_le
  have hlog_max : Real.log M = max (Real.log (4 / 3)) (Real.log (1 + (2 : ℝ) ^ (-k))) := by
    simp only [M]
    by_cases hcmp : (4 : ℝ) / 3 ≤ 1 + (2 : ℝ) ^ (-k)
    · rw [max_eq_right hcmp, max_eq_right (Real.log_le_log (by norm_num) hcmp)]
    · push Not at hcmp
      have h2p : (0 : ℝ) < 1 + (2 : ℝ) ^ (-k) := by positivity
      rw [max_eq_left hcmp.le, max_eq_left (Real.log_le_log h2p hcmp.le)]
  calc binEntropy d - Real.log (2 * ρ) + k * d * Real.log (2 * ρ - 1 / 2)
      ≤ Real.log ((1 + a) / x) := hstep1
    _ ≤ Real.log M := hlog_le
    _ = max (Real.log (4 / 3)) (Real.log (1 + (2 : ℝ) ^ (-k))) := hlog_max

/-! ## Section 4: Sharp Regime Comparisons Against Stănică's Constant -/

/-- Ordinary region (`k = 3/2`): the binary Hamming covering-code constant strictly beats
the shared `3/4`-union mask (`ln(1 + 2^(-3/2)) > ln(4/3)`). -/
theorem ordinary_signed_beats_union :
    Real.log (4 / 3 : ℝ) < Real.log (1 + (2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
  apply Real.log_lt_log (by norm_num)
  -- Equivalently 1/3 < 2^(-3/2) ⇔ (1/3)^2 < 2^(-3) = 1/8 ⇔ 8 < 9!
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith

/-- Transition curvature (`k = 2`): the shared `3/4`-union mask strictly beats the binary
Hamming covering code (`ln(4/3) > ln(1 + 2^(-2)) = ln(5/4)`). -/
theorem transition_union_beats_signed :
    Real.log (1 + (2 : ℝ) ^ (-(2 : ℝ))) < Real.log (4 / 3 : ℝ) := by
  apply Real.log_lt_log (by positivity)
  have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

/-- Our all-input secondary constant `ln(4/3) / 25` is exactly twice Stănică's `ln(4/3) / 50`. -/
theorem all_input_doubles_stanica :
    Real.log (4 / 3 : ℝ) / 25 = 2 * (Real.log (4 / 3 : ℝ) / 50) := by
  ring

/-- Our ordinary/balanced secondary constant `(2/25) * ln(1 + 2^(-3/2))` is strictly greater
than `4.2 * (ln(4/3) / 50)` (more than 4.2x Stănică's constant). -/
theorem ordinary_exceeds_four_point_two_stanica :
    (21 / 5 : ℝ) * (Real.log (4 / 3 : ℝ) / 50)
      < (2 / 25 : ℝ) * Real.log (1 + (2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
  -- Equivalently 21 * ln(4/3) < 20 * ln(1 + 2^(-3/2)) ⇔ (4/3)^21 < (1 + 2^(-3/2))^20
  have h1 : (0 : ℝ) < (4 / 3 : ℝ) := by norm_num
  have h2 : (0 : ℝ) < 1 + (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  -- Lower bound 2^(-3/2) > 707/2000 (since (707/2000)^2 = 499849/4000000 < 500000/4000000 = 1/8)
  have hlb : (707 / 2000 : ℝ) < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hsq : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = 1 / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith
  have hpow : ((4 / 3 : ℝ) ^ 21) < ((2707 / 2000 : ℝ) ^ 20) := by norm_num
  have hpow2 : ((2707 / 2000 : ℝ) ^ 20) < (1 + (2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 20 := by
    gcongr
    linarith
  have hlog : Real.log ((4 / 3 : ℝ) ^ 21) < Real.log ((1 + (2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 20) :=
    Real.log_lt_log (by positivity) (lt_trans hpow hpow2)
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Balanced-band exponent checks for Theorem 6.1(2):
for `N ≥ 1` and `h ≥ N^(-1/16)`, we have `N^(1/10) * h^(4/5) ≥ N^(1/20)`
(establishing the fixed-power gap `m / √z ≥ N^(1/20 - o(1))`), and at the sixth-root
threshold `h = N^(-1/18)`, `N^(1/5) * h^(3/5) = N^(1/6)`. -/
theorem balanced_band_exponent_gap {N h : ℝ} (hN : 1 ≤ N)
    (hh : N ^ (-(1 / 16 : ℝ)) ≤ h) :
    N ^ (1 / 20 : ℝ) ≤ N ^ (1 / 10 : ℝ) * h ^ (4 / 5 : ℝ) ∧
    N ^ (1 / 5 : ℝ) * (N ^ (-(1 / 18 : ℝ))) ^ (3 / 5 : ℝ) = N ^ (1 / 6 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hh0 : 0 ≤ N ^ (-(1 / 16 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
  constructor
  · have hpow : (N ^ (-(1 / 16 : ℝ))) ^ (4 / 5 : ℝ) ≤ h ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow hh0 hh (by norm_num)
    have hmul : N ^ (1 / 10 : ℝ) * (N ^ (-(1 / 16 : ℝ))) ^ (4 / 5 : ℝ)
        ≤ N ^ (1 / 10 : ℝ) * h ^ (4 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hN0 _).le
    have hlhs : N ^ (1 / 10 : ℝ) * (N ^ (-(1 / 16 : ℝ))) ^ (4 / 5 : ℝ) = N ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      congr 1
      norm_num
    linarith
  · rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    congr 1
    norm_num

end DeterministicFactoring
