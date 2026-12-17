import Colmez.EvaluationProduct
import Mathlib.NumberTheory.Padics.Complex

/-!
# Section 11.1. Rational primes and normalized sums of valuations

To compare the local column estimates with the number-field product
formula, expand the logarithm of the rational norm by prime factorization.
Each individual prime contribution is then the sum over all embeddings
into an algebraic closure of the corresponding p-adic field.
-/

noncomputable section

namespace Colmez

open NumberField
open scoped ComplexOrder Matrix

local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

private def factorLog (n p : ℕ) : ℝ :=
  (n.factorization p : ℝ) * Real.log p

private theorem factorLog_support (n : ℕ) :
    Function.support (factorLog n) ⊆ (n.factorization.support : Set ℕ) := by
  intro p hp
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact fun h => hp (by simp [factorLog, h])

private theorem factorLog_sum (n : ℕ) :
    ∑ᶠ p, factorLog n p = Real.log n := by
  rw [finsum_eq_finsetSum_of_support_subset _ (factorLog_support n),
    Real.log_nat_eq_sum_factorization]
  rfl

/-- The rational logarithmic product formula in the normalization of
`padicValRat`. -/
theorem sum_padicValRat_log {q : ℚ} (hq : q ≠ 0) :
    (∑ᶠ p : Nat.Primes, (padicValRat p q : ℝ) * Real.log p.val) = Real.log (q : ℝ) := by
  have hf (n : ℕ) : Function.HasFiniteSupport (factorLog n) :=
    n.factorization.support.finite_toSet.subset (factorLog_support n)
  have hnum : (q.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hnatabs : (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  calc
    _ = ∑ᶠ p : Nat.Primes, (factorLog q.num.natAbs p - factorLog q.den p) := by
      apply finsum_congr
      intro p
      simp only [factorLog, Nat.factorization_def _ p.property, padicValRat_def,
        padicValInt, Int.cast_sub, Int.cast_natCast, sub_mul]
    _ = ∑ᶠ p : ℕ, (factorLog q.num.natAbs p - factorLog q.den p) := by
      change (∑ᶠ p : Subtype Nat.Prime,
        (factorLog q.num.natAbs p.val - factorLog q.den p.val)) = _
      rw [finsum_subtype_eq_finsum_cond (f := fun p =>
        factorLog q.num.natAbs p - factorLog q.den p) Nat.Prime]
      apply finsum_congr
      intro p
      by_cases hp : p.Prime
      · simp [hp]
      · simp [hp, factorLog, Nat.factorization_eq_zero_of_not_prime _ hp]
    _ = _ := by
      rw [finsum_sub_distrib (hf _) (hf _), factorLog_sum, factorLog_sum,
        Rat.cast_def, Real.log_div hnum hden, hnatabs, Real.log_abs]

variable {K : Type*} [Field K] [NumberField K]

/-- Take the norm of the product of all embeddings, in either completion. -/
theorem sum_log_all_embeddings (F : Type*) [NormedField F] [CharZero F] [IsAlgClosed F]
    {x : K} (hx : x ≠ 0) :
    (∑ σ : K →+* F, Real.log ‖σ x‖) = Real.log ‖(Algebra.norm ℚ x : F)‖ := by
  have hn (σ : K →+* F) : ‖σ x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hx)
  rw [← Real.log_prod (fun σ _ => hn σ), Fintype.prod_equiv (RingHom.equivRatAlgHom K F)
    (fun σ => ‖σ x‖) (fun σ => ‖σ x‖) (fun σ => rfl), ← norm_prod,
    ← Algebra.norm_eq_prod_embeddings]
  simp

/-- Sum of the local logarithmic contributions at the embeddings above `p`. -/
def padicContribution (x : K) (p : Nat.Primes) : ℝ :=
  ∑ ι : K →+* PadicAlgCl p.val, -Real.log ‖ι x‖

theorem padicContribution_eq {x : K} (hx : x ≠ 0) (p : Nat.Primes) :
    padicContribution x p = (padicValRat p (Algebra.norm ℚ x) : ℝ) * Real.log p.val := by
  have hq : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hp : padicNorm p (Algebra.norm ℚ x) =
      (p.val : ℚ) ^ (-padicValRat p (Algebra.norm ℚ x)) := by simp [padicNorm, hq]
  rw [padicContribution, Finset.sum_neg_distrib, sum_log_all_embeddings _ hx,
    ← map_ratCast (algebraMap ℚ_[p.val] (PadicAlgCl p.val)), PadicAlgCl.norm_extends,
    Padic.eq_padicNorm, hp, Rat.cast_zpow, Real.log_zpow]
  simp

/-- Exact conversion from finite places normalized by residue-field size
to the sum of p-adic embeddings with `|p| = p⁻¹`. -/
theorem sum_padicContribution_eq_finite {x : K} (hx : x ≠ 0) :
    (∑ᶠ p : Nat.Primes, padicContribution x p) =
      ∑ᶠ w : FinitePlace K, -Real.log (w x) := by
  rw [← sum_log_embeddings_eq_finite hx, sum_log_all_embeddings _ hx]
  simp_rw [padicContribution_eq hx]
  rw [sum_padicValRat_log (Algebra.norm_ne_zero_iff.mpr hx), ← Complex.ofReal_ratCast,
    Complex.norm_real, Real.norm_eq_abs, Real.log_abs]

/-- Finiteness is for the signed sum at each rational prime. It follows
from the numerator and denominator of the norm, even when cancellation
occurs between places above a prime. -/
theorem padicContribution_finite {x : K} (hx : x ≠ 0) :
    Function.HasFiniteSupport (padicContribution x) := by
  let q := Algebra.norm ℚ x
  let t := q.num.natAbs.factorization.support ∪ q.den.factorization.support
  apply Set.Finite.of_finite_image (f := fun p : Nat.Primes => p.val) _
    (fun _ _ _ _ he => Subtype.ext he)
  apply t.finite_toSet.subset
  rintro _ ⟨p, hp, rfl⟩
  by_contra hh
  have hn : q.num.natAbs.factorization p.val = 0 :=
    not_not.mp fun h => hh (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
  have hd : q.den.factorization p.val = 0 :=
    not_not.mp fun h => hh (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
  rw [Nat.factorization_def _ p.property] at hn hd
  apply hp
  rw [padicContribution_eq hx, padicValRat_def, padicValInt, hn, hd]
  simp

variable {r : ℕ} {J L : Type*} [Fintype J] [Fintype L]

/-- For a nonterminal prime, the two lists give the same total gain after
permuting embeddings. Each embedding may use its own representatives. -/
theorem padicContribution_lower (c : K →+* K) (hc : Function.Involutive c)
    (G : Matrix J J K) (V : Matrix J (Fin r) K) (hD : evaluationDet c G V ≠ 0)
    (p : Nat.Primes) (a : (K →+* PadicAlgCl p.val) → ℝ)
    (hG : ∀ (ι : K →+* PadicAlgCl p.val) i j, ‖ι (G i j)‖ ≤ 1)
    (hV : ∀ ι : K →+* PadicAlgCl p.val, ∃ U : Matrix J J K, (U.map c)ᵀ * G * U = G ∧
      (∀ i j, ‖ι (c ((U * V) i j))‖ ≤ Real.exp (-a (ι.comp c))) ∧
      (∀ i j, ‖ι ((U * V) i j)‖ ≤ Real.exp (-a ι))) :
    2 * r * (∑ ι, a ι) ≤ padicContribution (evaluationDet c G V) p := by
  let ρ : Equiv.Perm (K →+* PadicAlgCl p.val) :=
    Function.Involutive.toPerm (fun ι => ι.comp c) (by
      intro ι
      ext x
      exact congrArg ι (hc x))
  calc
    _ = ∑ ι, r * (a (ρ ι) + a ι) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp ρ a]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro ι _
      obtain ⟨U, hU, h₁, h₂⟩ := hV ι
      have he := evaluationDet_translate c G U hU V
      have h := finite_log_evaluationDet_le c G (U * V) ι (he ▸ hD) (hG ι) h₁ h₂
      rw [he, Fintype.card_fin, le_neg] at h
      exact h

/-- Comparison for any finite set of rational primes, including all primes
where a loss is charged. Integrality outside this set allows the omitted
contributions to be discarded. -/
theorem evaluation_prime_sum_le (c : K →+* K) (hc : Function.Involutive c)
    (G : Matrix J J K) (V : Matrix J (Fin r) K)
    (σ₀ : K →+* ℂ) (hσ₀ : ∀ x, σ₀ (c x) = star (σ₀ x))
    (hpos : (G.map σ₀).PosDef) (hinj : Function.Injective (V.map σ₀).mulVec)
    (T : Matrix L J ℂ) (hG : ∀ σ : K →+* ℂ, G.map σ = Tᴴ * T)
    (B : (K →+* ℂ) → ℝ)
    (hB : ∀ (σ : K →+* ℂ) i, ‖hilbertColumns (T * V.map σ) i‖ ^ 2 ≤ Real.exp (B σ))
    (s : Finset Nat.Primes) (A : Nat.Primes → ℝ)
    (hA : ∀ p ∈ s, A p ≤ padicContribution (evaluationDet c G V) p)
    (hout : ∀ p ∉ s, 0 ≤ padicContribution (evaluationDet c G V) p) :
    (∑ p ∈ s, A p) ≤ r * ∑ σ, B σ := by
  classical
  have hD := evaluationDet_ne_zero c G V σ₀ hσ₀ hpos hinj
  have h := evaluation_product_formula_le c hc G V σ₀ hσ₀ hpos hinj T hG B hB
  have hf := padicContribution_finite hD
  rw [← sum_padicContribution_eq_finite hD,
    finsum_eq_finsetSum_of_support_subset _ (s := s ∪ hf.toFinset)
      (fun p hp => Finset.mem_union_right _ (hf.mem_toFinset.mpr hp))] at h
  exact (Finset.sum_le_sum hA).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    Finset.subset_union_left (fun p _ hp => hout p hp)).trans h)

/-- Local hypothesis at the terminal prime. The two clearing matrices may
differ. Their determinant bounds are the output of
`clear_evaluation_columns`, with `cost` an upper bound on either colength
times the negative log norm of a uniformizer. -/
def TerminalClearing (c : K →+* K) (G : Matrix J J K) (V : Matrix J (Fin r) K)
    (N : Nat.Primes) (b cost : ℝ) : Prop :=
  ∀ ι : K →+* PadicAlgCl N.val,
    ∃ (U : Matrix J J K) (A B : Matrix (Fin r) (Fin r) (PadicAlgCl N.val)),
      (U.map c)ᵀ * G * U = G ∧ Real.exp (-cost) ≤ ‖A.det‖ ∧ Real.exp (-cost) ≤ ‖B.det‖ ∧
      (∀ i j, ‖((U * V).map (ι.comp c) * A) i j‖ ≤ Real.exp (2 * b)) ∧
      (∀ i j, ‖((U * V).map ι * B) i j‖ ≤ Real.exp (2 * b))

omit [NumberField K] in
/-- Construct the terminal clearing data directly from a source sublattice
and the two integral-gauge estimates. The index is charged once per list. -/
theorem TerminalClearing.of_lattice {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M]
    (c : K →+* K) (G : Matrix J J K) (V : Matrix J (Fin r) K) (N : Nat.Primes)
    (S : Submodule R M) (hs : Module.length R (M ⧸ S) < ⊤) {δ b cost : ℝ} (hδ : 0 ≤ δ)
    (hc : ((Module.length R (M ⧸ S)).toNat : ℝ) * δ ≤ cost)
    (h : ∀ ι : K →+* PadicAlgCl N.val, ∃ (U : Matrix J J K)
      (φ : R →+* PadicAlgCl N.val) (f g : (Fin r → R) →ₗ[R] M),
      (U.map c)ᵀ * G * U = G ∧
      (∀ x : R, x ≠ 0 → ‖φ x‖ =
        Real.exp (-((IsDiscreteValuationRing.addVal R x).toNat : ℝ) * δ)) ∧
      (∀ x, f x ∈ S → ∀ i,
        ‖((U * V).map (ι.comp c) *ᵥ (φ ∘ x)) i‖ ≤ Real.exp (2 * b)) ∧
      (∀ x, g x ∈ S → ∀ i, ‖((U * V).map ι *ᵥ (φ ∘ x)) i‖ ≤ Real.exp (2 * b))) :
    TerminalClearing c G V N b cost := by
  intro ι
  obtain ⟨U, φ, f, g, hU, hφ, h₁, h₂⟩ := h ι
  obtain ⟨A, hA, ha⟩ := clear_evaluation_columns φ hδ hφ S hs f _ h₁
  obtain ⟨B, hB, hb⟩ := clear_evaluation_columns φ hδ hφ S hs g _ h₂
  rw [neg_mul] at hA hB
  have hle := Real.exp_le_exp.mpr (neg_le_neg hc)
  exact ⟨U, A, B, hU, hle.trans hA, hle.trans hB, ha, hb⟩

/-- Total contribution at the terminal prime, in unnormalized sums. -/
theorem padicContribution_terminal_lower (c : K →+* K) (G : Matrix J J K)
    (V : Matrix J (Fin r) K) (hD : evaluationDet c G V ≠ 0) (N : Nat.Primes)
    {b cost : ℝ} (hG : ∀ (ι : K →+* PadicAlgCl N.val) i j, ‖ι (G i j)‖ ≤ 1)
    (hN : TerminalClearing c G V N b cost) :
    -(Module.finrank ℚ K : ℝ) * (4 * r * b + 2 * cost) ≤
      padicContribution (evaluationDet c G V) N := by
  calc
    _ = ∑ _ : K →+* PadicAlgCl N.val, -(4 * r * b + 2 * cost) := by
      rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro ι _
      obtain ⟨U, A, B, hU, hA, hB, h₁, h₂⟩ := hN ι
      apply neg_le_neg
      have he := evaluationDet_translate c G U hU V
      have hd := (map_ne_zero_iff ι ι.injective).mpr
        (show evaluationDet c G (U * V) ≠ 0 by rwa [he])
      rw [← he, evaluationDet_at_finite]
      rw [evaluationDet_at_finite] at hd
      apply (cleared_mixed_log_le _ _ _ hd (hG ι) A B hA hB h₁ h₂).trans
      rw [Fintype.card_fin]
      exact le_of_eq (by ring)

/-- The normalized comparison of Section 11.1 before Stirling. The value
`a p ι` is the net logarithmic gain per column, including the local error
and the factor `log p`. With `b = m f b₀ log N` the last term absorbs the
entire terminal cost. No dimension of the target occurs in the result. -/
theorem normalized_image_bound (c : K →+* K) (hc : Function.Involutive c)
    (G : Matrix J J K) (V : Matrix J (Fin r) K) (hr : 0 < r)
    (σ₀ : K →+* ℂ) (hσ₀ : ∀ x, σ₀ (c x) = star (σ₀ x))
    (hpos : (G.map σ₀).PosDef) (hinj : Function.Injective (V.map σ₀).mulVec)
    (T : Matrix L J ℂ) (hG : ∀ σ : K →+* ℂ, G.map σ = Tᴴ * T)
    (B : (K →+* ℂ) → ℝ)
    (hB : ∀ (σ : K →+* ℂ) i, ‖hilbertColumns (T * V.map σ) i‖ ^ 2 ≤ Real.exp (B σ))
    (s : Finset Nat.Primes) (N : Nat.Primes) (hNs : N ∉ s)
    (a : ∀ p : Nat.Primes, (K →+* PadicAlgCl p.val) → ℝ)
    (htail : ∀ p ∉ s, p ≠ N → ∀ ι, 0 ≤ a p ι)
    (hint : ∀ (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) i j, ‖ι (G i j)‖ ≤ 1)
    (hloc : ∀ (p : Nat.Primes), p ≠ N → ∀ ι : K →+* PadicAlgCl p.val,
      ∃ U : Matrix J J K, (U.map c)ᵀ * G * U = G ∧
      (∀ i j, ‖ι (c ((U * V) i j))‖ ≤ Real.exp (-a p (ι.comp c))) ∧
      (∀ i j, ‖ι ((U * V) i j)‖ ≤ Real.exp (-a p ι)))
    {D b cost : ℝ} (hb : 0 ≤ b) (hrank : D ≤ 2 * r) (hcost : cost ≤ D * b)
    (hN : TerminalClearing c G V N b cost) :
    2 * (∑ p ∈ s, (∑ ι, a p ι) / Module.finrank ℚ K) ≤
      (∑ σ, B σ) / Module.finrank ℚ K + 8 * b := by
  classical
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hD := evaluationDet_ne_zero c G V σ₀ hσ₀ hpos hinj
  let gain (p : Nat.Primes) := 2 * r * ∑ ι, a p ι
  have hg (p : Nat.Primes) (hp : p ≠ N) : gain p ≤ padicContribution (evaluationDet c G V) p :=
    padicContribution_lower c hc G V hD p (a p) (hint p) (hloc p hp)
  let tot := fun p => if p = N then -d * (4 * r * b + 2 * cost) else gain p
  have hfield : (∑ p ∈ insert N s, tot p) ≤ r * ∑ σ, B σ := by
    apply evaluation_prime_sum_le c hc G V σ₀ hσ₀ hpos hinj T hG B hB
    · intro p _
      by_cases hp : p = N
      · subst p
        simpa only [tot, d, ↓reduceIte] using
          padicContribution_terminal_lower c G V hD N (hint N) hN
      · simpa only [tot, hp, ↓reduceIte] using hg p hp
    · intro p hp
      rw [Finset.mem_insert, not_or] at hp
      exact (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)
        (Finset.sum_nonneg (fun i _ => htail p hp.2 hp.1 i))).trans (hg p hp.1)
  have hsum : (∑ p ∈ s, tot p) = 2 * r * ∑ p ∈ s, ∑ ι, a p ι := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p ≠ N := by rintro rfl; exact hNs hp
    simp [tot, hne, gain]
  have htotN : tot N = -d * (4 * r * b + 2 * cost) := by simp [tot]
  rw [Finset.sum_insert hNs, hsum, htotN] at hfield
  have hc' := hcost.trans (mul_le_mul_of_nonneg_right hrank hb)
  have hcost' := mul_le_mul_of_nonneg_left hc' hd.le
  rw [← Finset.sum_div, ← mul_div_assoc]
  change _ / d ≤ _ / d + _
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  apply le_of_mul_le_mul_left _ hr'
  linarith only [hfield, hcost']

end Colmez
