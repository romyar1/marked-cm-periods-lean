import New.UpperBound.Objects.LiftLawsModuloN
import SharedLean.CM.PrimitiveVectors
import Colmez.EvaluationTerminal

/-!
# The common scalar in the terminal gluing identity

For the split-level representations of the lift law, the cardinality
of each intermediate primitive locus is computed over the actual set
of places. The same scalar works on the entire ramified source.
-/

noncomputable section
open New New.IsSplitLevel Matrix Finset
open scoped Classical
namespace Colmez.Terminal

variable {E : Type} [Field E] {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]

theorem primitive_card (n : Type) [Fintype n] [DecidableEq n] :
    (primitiveVectors (P := P) (N := N) n).card =
      (N ^ Fintype.card n - 1) ^ P.card := by
  have h := SharedLean.CM.primitive_count n P (ZMod N)
  rw [ZMod.card,Fintype.card_coe] at h
  refine Eq.trans (congrArg Finset.card ?_) h
  ext y
  simp only [primitiveVectors,mem_filter,mem_univ,true_and]

def glueScalar (N t f : ℕ) (rank : ℕ → ℕ) (d γ : ℕ → ℂ) : ℂ :=
  ∏ i ∈ range t, d i * (((N ^ rank i - 1) ^ f : ℕ) : ℂ) *
    ∏ j ∈ range (2 * i + 2), γ j

theorem scalar_bound (ρ : ℂ →+* PadicAlgCl N)
    (t f b : ℕ) (rank : ℕ → ℕ) (d γ : ℕ → ℂ)
    (hd : ∀ j < t, ‖ρ (d j)‖ ≤ (N : ℝ) ^ (2 * f * b))
    (hγ : ∀ i < 2 * t, ‖ρ (γ i)‖ ≤ 1) :
    ‖ρ (glueScalar N t f rank d γ)‖ ≤ (N : ℝ) ^ (2 * t * f * b) := by
  simp only [glueScalar,map_prod,map_mul,map_natCast]
  exact glued_scalar_norm_le t f b (ρ ∘ d) (ρ ∘ γ) (fun j => (N ^ rank j - 1) ^ f) hd hγ

variable [CMType E] [WeilData E] [Λ : IsSplitLevel P N]
    {X : ℕ → Type} [∀ j : ℕ, Fintype (X j)] [∀ j : ℕ, DecidableEq (X j)]
    (π : ∀ j : ℕ, Rep ℂ (GL (X j ⊕ Unit) (LocProd P)))
    {L : ∀ j : ℕ,
      (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1)}
    {γ : ℕ → ℂ}

theorem glued_eq (law : ∀ j, LiftLaw (π j) (π (j + 1)) (L j) (γ j))
    {φ : π 0} (hφ : φ ∈ ramified (π 0)) (d : ℕ → ℂ) (t : ℕ) :
    compUpTo (M := fun i : ℕ => π (2 * i)) (gluedLift π L d) t φ =
      glueScalar N t P.card (fun j => Fintype.card (X (2 * j + 1) ⊕ Unit)) d γ •
        compUpTo (fun i : ℕ => L i directDatum) (2 * t) ((upOperator (π 0) ^ t) φ) := by
  simpa only [glueScalar,primitive_card,nsmul_eq_mul,mul_assoc] using
    compUpTo_gluedLift_eq_smul π law (d := d) hφ t

theorem common_scalar (law : ∀ j, LiftLaw (π j) (π (j + 1)) (L j) (γ j))
    (ρ : ℂ →+* PadicAlgCl N) (d : ℕ → ℂ) (t b : ℕ)
    (hd : ∀ j < t, ‖ρ (d j)‖ ≤ (N : ℝ) ^ (2 * P.card * b))
    (hγ : ∀ i < 2 * t, ‖ρ (γ i)‖ ≤ 1) :
    ∃ c : ℂ, ‖ρ c‖ ≤ (N : ℝ) ^ (2 * t * P.card * b) ∧
      ∀ φ ∈ ramified (π 0), compUpTo (M := fun i : ℕ => π (2 * i)) (gluedLift π L d) t φ =
        c • compUpTo (fun i : ℕ => L i directDatum) (2 * t) ((upOperator (π 0) ^ t) φ) :=
  ⟨_,scalar_bound ρ t _ b _ d γ hd hγ,fun _ hφ => glued_eq π law hφ d t⟩

end Colmez.Terminal
