import ColmezArithmetic.TerminalAdelicMatrix

/-!
# Reading a matrix as linear combinations of ordinary forms

The only integral structure on the supplied list is the ordinary
one. In the expansion hypothesis the iterate has already been moved
to the marked ball, where the direct lift is evaluated.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Gf NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {N : ℕ} [hN : Fact N.Prime]
    (ι : ℂ ≃+* PadicAlgCl N) [PadicPlace N] (hι : ιₚ = complexToCp ι)
    [Λ : IsSplitLevel (weightPlaces E ι) N] (i : n ⊕ Unit ≃ R)
    (S : Finset (FinPlace E)) (K : Subgroup (Gf E R)) (κ : InfinitePlace E → ℕ → ℕ)
    {Z : Type} {r t b f : ℕ}

local notation "Pₜ" => weightPlaces E ι
local notation "b₀" => basis (P := Pₜ) i S
local notation "d₀" => dualBasis (P := Pₜ) i S

def rowCombination (φ : Fin r → AlgForm R κ 0) :=
  Fintype.linearCombination embValRing φ

omit [WeilData E] in
theorem row_combination (φ : Fin r → AlgForm R κ 0) (z : Fin r → embValRing) :
    rowCombination κ φ z = ∑ j, (z j : ℂ) • φ j := by
  rw [rowCombination,Fintype.linearCombination_apply]
  rfl

theorem up_combination (t : ℕ) (φ : Fin r → AlgForm R κ 0) (z : Fin r → embValRing) :
    (adelicUp ι i S κ ^ t) (rowCombination κ φ z) =
      (upOperator (formRep i b₀ κ 0 Pₜ) ^ t) (∑ j, (z j : ℂ) • φ j) := by
  rw [row_combination]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
    rfl

include hι in
set_option maxHeartbeats 650000 in
theorem reads_of_short (φ : Fin r → AlgForm R κ 0)
    (hp : ∀ j, φ j ∈ levelSpace (algFormRep κ 0) K)
    (hs : ∀ j, GaugeLe 1 1 (φ j)) (V : Matrix Z (Fin r) (PadicAlgCl N))
    (he : ∀ z : Fin r → embValRing, GaugeLe b₀ 1
        ((upOperator (formRep i b₀ κ 0 Pₜ) ^ t) (∑ j, (z j : ℂ) • φ j)) →
      ∀ a, Nonempty (DirectExpansion N t f b ((V *ᵥ (coefficient ι ∘ z)) a))) :
    Reading ι i S K κ t f b V := by
  unfold Reading
  refine ⟨rowCombination κ φ,fun z => ?_,fun z hz => he z ?_⟩
  · rw [rowCombination,Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ ⟨hp j,ordinary_dual ι i S hι (hs j)⟩
  · rw [← up_combination]
    exact hz.2

def Ready (t : ℕ) (φ : AlgForm R κ 0) : Prop :=
  GaugeLe b₀ 1 ((upOperator (formRep i b₀ κ 0 Pₜ) ^ t) φ)

include hι in
set_option maxHeartbeats 550000 in
theorem reads_level (φ : Fin r → ↥(levelSpace (algFormRep κ 0) K))
    (hs : ∀ j, GaugeLe 1 1 (φ j).val) (V : Matrix Z (Fin r) (PadicAlgCl N))
    (he : ∀ z : Fin r → embValRing, Ready ι i S κ t (∑ j, (z j : ℂ) • φ j).val →
      ∀ a, Nonempty (DirectExpansion N t f b ((V *ᵥ (coefficient ι ∘ z)) a))) :
    Reading ι i S K κ t f b V := by
  refine reads_of_short ι hι i S K κ (fun j => (φ j).val) (fun j => (φ j).prop) hs V ?_
  intro z hz
  apply he z
  rw [Submodule.coe_sum]
  exact hz

end Colmez.Terminal
