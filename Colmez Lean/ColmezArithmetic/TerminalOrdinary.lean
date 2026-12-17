import Lib.GLn.Dual
import ColmezArithmetic.TerminalBasisGauge
import ColmezArithmetic.TerminalSource

/-!
# The ordinary and dual integral structures

The ordinary-to-dual inclusion follows the proof of Axiom Math,
New/UpperBound/Divisibility/ColengthAtLevel.lean, lines 124–144,
revision c578e9b1 (Apache 2.0). The subsequent exact test uses
the Schur action on an arbitrary distinguished coordinate.
-/
noncomputable section
open New NumberField New.IsSplitLevel New.Space New.Exchange New.Gf Matrix Finset
open scoped Classical Matrix
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {N : ℕ} [Fact N.Prime]
    (ι : ℂ ≃+* PadicAlgCl N) [Λ : IsSplitLevel (weightPlaces E ι) N]
    (i : n ⊕ Unit ≃ R) (S : Finset (FinPlace E))
    {κ : InfinitePlace E → ℕ → ℕ}

local notation "Pₜ" => weightPlaces E ι
variable [PadicPlace N] (hι : ιₚ = complexToCp ι)
include hι

set_option maxHeartbeats 1000000 in
theorem ordinary_dual {φ : AlgForm R κ 0} (hφ : GaugeLe 1 1 φ) :
    GaugeLe (dualBasis (P := Pₜ) i S) 1 φ := by
  intro g
  let d := basis (P := Pₜ) i (Pₜ \ S)
  have hd : dualBasis (P := Pₜ) i S = d⁻¹ := dual_complement i S
  let A (τ : InfinitePlace E) : Matrix R R ℂ_[N] :=
    (GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val).val
  have hA (τ : InfinitePlace E) (a b : R) : ‖A τ a b‖ ≤ 1 := by
    simp only [A,d,hι,map_basis,coe_diagGL,diagonal_apply]
    split_ifs <;> simp [norm_p_lt_one.le]
  let ξ : WeylIndex R κ → ℂ_[N] := weylRep κ 0 (fun τ : InfinitePlace E =>
    GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * 1)⁻¹.val) *ᵥ ιₚ ∘ φ.val g
  calc
    _ = ‖schur κ A *ᵥ ξ‖ := by simp [hd,weylGauge,weylRep,A,ξ,-coe_units_inv]
    _ ≤ ‖ξ‖ := New.Rows.norm_schur_mulVec_le .refl hA ξ
    _ ≤ 1 := hφ g

set_option maxHeartbeats 1000000 in
theorem full_gauge (v : WeylIndex R κ → ℂ) :
    weylGauge κ 0 (basis (P := Pₜ) i Pₜ) v =
      ‖schur κ (fun _ : InfinitePlace E => Arch.inverseLast (i (.inr ())) (N : ℂ_[N]))
         *ᵥ (ιₚ ∘ v)‖ := by
  have he : (diagGL (fun r : R => if r = i (.inr ()) then
      Units.mk0 (N : ℂ_[N]) NeZero.out else 1))⁻¹.val =
      Arch.inverseLast (i (.inr ())) (N : ℂ_[N]) := by
    rw [← map_inv,coe_diagGL,Arch.inverseLast]
    congr 1
    funext r
    by_cases h : r = i (.inr ()) <;> simp [h]
  simp [weylGauge,weylRep,hι,map_full,he,-coe_units_inv]

end Colmez.Terminal
