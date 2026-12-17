import ColmezArithmetic.LabelDegree
import ColmezArithmetic.NewmanFrobenius
import Colmez.EvaluationWindow
import Lib.ClassField.Places.ValuationSubrings

/-!
# Actual residue fibres at a p-adic embedding

The set of labels inducing a given Frobenius power on the residue field
is defined by a strict norm inequality on every algebraic integer.
The difference-ideal factorization identifies this set with a single
inertia coset acting on the original mark, including at wild primes.
-/

noncomputable section
open New NumberField SharedLean.CM New.Colmez Finset
open scoped Classical Pointwise
namespace Colmez
local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)

/-- The labels inducing the residue embedding h steps after τ. -/
def residueFiber (τ : X) (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) (h : ℕ) : Finset X :=
  univ.filter fun ρ => ∀ x : 𝓞 E, ‖ι (ρ x - (τ x) ^ (p.val ^ h))‖ < 1

/-- Fraction of the residue fibre outside the designated CM type. -/
def residueExit (S : Set X) (τ : X) (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val)
    (h : ℕ) : ℝ :=
  ((residueFiber τ p ι h).filter (· ∉ S)).card / ((residueFiber τ p ι h).card : ℝ)

/-- Frobenius on integers, iterated in the residue field. -/
theorem PrimeLift.pow_frob_mod {p : ℕ} (v : PrimeLift K p) (h : ℕ) (x : 𝓞 K) :
    (Ideal.Quotient.mk v.ideal) ((v.frob ^ h) • x) = (Ideal.Quotient.mk v.ideal) (x ^ (p ^ h)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.mpr (v.frob_mod _), map_pow, ih, ← map_pow,
      ← pow_mul, pow_succ]

variable [IsGalois ℚ K]

/-- Inertia acts transitively on labels that agree on the residue field.
Here the labels are of the possibly nonnormal field E. -/
theorem same_residue_iff_inertia {P : Ideal (𝓞 K)} (hp : P.IsPrime) (τ ρ : X) :
    (∀ x : 𝓞 E, integralLabel ρ x - integralLabel τ x ∈ P) ↔
      ∃ i : P.inertia G, i.val • τ = ρ := by
  constructor
  · intro h
    by_cases he : ρ = τ
    · exact ⟨1, he.symm⟩
    have hd : diffIdeal (integralLabel ρ) (integralLabel τ) ≤ P := by
      rw [diffIdeal, Ideal.span_le]
      rintro _ ⟨x, rfl⟩
      exact h x
    rw [difference_over_fiber (integer_full_product K) τ ρ he, hp.prod_le] at hd
    obtain ⟨g, hg, hP⟩ := hd
    refine ⟨⟨g, fun x => hP ?_⟩, (mem_filter.mp hg).2⟩
    exact Ideal.subset_span ⟨x, rfl⟩
  · rintro ⟨i, rfl⟩ x
    exact i.property (integralLabel τ x)

variable {p : Nat.Primes}

/-- Exact orbit description of the Frobenius fibre at the prime
specified by the embedding. The conjugator points from v to ι. -/
theorem PrimeLift.mem_residueFiber_iff (v : PrimeLift K p.val) (τ ρ : X)
    (ι : K →+* PadicAlgCl p.val) (s : G) (hs : s • v.ideal = (placeOfEmb ι).asIdeal) (h : ℕ) :
    ρ ∈ residueFiber τ p ι h ↔ ∃ i : v.ideal.inertia G, (s * (v.frob ^ h * i.val) * s⁻¹) • τ = ρ := by
  have := v.prime
  have hf : (v.frob ^ h) • v.ideal = v.ideal := MulAction.mem_stabilizer_iff.mp
    (Subgroup.pow_mem _ (IsArithFrobAt.mem_stabilizer v.arith) h)
  have he (x : 𝓞 E) : ‖ι (ρ x - (τ x) ^ (p.val ^ h))‖ < 1 ↔
      integralLabel ((v.frob ^ h)⁻¹ • (s⁻¹ • ρ)) x - integralLabel (s⁻¹ • τ) x ∈ v.ideal := by
    change ‖ι ((integralLabel ρ x - integralLabel τ x ^ (p.val ^ h) : 𝓞 K) : K)‖ < 1 ↔ _
    rw [← mem_placeOfEmb, ← hs, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub,
      smul_pow', ← Ideal.Quotient.eq, ← v.pow_frob_mod, Ideal.Quotient.eq]
    have hmem (a : 𝓞 K) : a ∈ v.ideal ↔ (v.frob ^ h)⁻¹ • a ∈ v.ideal := by
      exact (congrArg (fun I : Ideal (𝓞 K) => a ∈ I) hf.symm).to_iff.trans
        Ideal.mem_pointwise_smul_iff_inv_smul_mem
    rw [hmem, smul_sub, inv_smul_smul]
    rfl
  rw [residueFiber, mem_filter, and_iff_right (mem_univ _)]
  simp_rw [he]
  rw [same_residue_iff_inertia v.prime]
  refine exists_congr fun i => ?_
  rw [← smul_eq_iff_eq_inv_smul, ← smul_eq_iff_eq_inv_smul, mul_smul, mul_smul, mul_smul]

end Colmez
