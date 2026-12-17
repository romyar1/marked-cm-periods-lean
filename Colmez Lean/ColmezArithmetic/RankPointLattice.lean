import ColmezArithmetic.RankStageSign
import New.Spanning.Unfolding.Setup

/-!
# The finite lattice basis in Bessel coordinates

This generalizes the lattice calculation of Axiom Math,
`New/Spanning/Unfolding/FillingAdmissible.lean`, lines 55–130 at
revision c578e9b1 under Apache 2.0. See `third_party/erh-totally-real`.
The distinguished compact coordinate and the string indexing are
specified by equivalences, independently of the arithmetic data.
-/
noncomputable section
open New New.Shape NumberField Matrix Unitary Units
open scoped Classical

namespace Colmez.RankFilling

variable {E X : Type} [Field E] [CMType E] [DecidableEq X] {𝔰 : Shape}

set_option maxHeartbeats 1400000 in
theorem graded_basis (S : Filling E 𝔰) (e : 𝔰.κ ⊕ Fin (2*𝔰.ϱ+1) ≃ 𝔰.BesselIndex)
    (ha : ∀ a, e.symm (.inl a) = .inr ⟨a.val, by omega⟩)
    (hx : ∀ i, e.symm (.inr (.inl (.inl i))) = .inl i)
    (hz : ∀ i, e.symm (.inr (.inl (.inr i))) = .inr ⟨𝔰.ϱ, by omega⟩)
    (hb : ∀ b, e.symm (.inr (.inr b)) = .inr ⟨2*𝔰.ϱ-b.val, by omega⟩)
    (f : X ⊕ Unit ≃ 𝔰.κ) (hf : f (.inr ()) = 𝔰.k₀)
    (a : (𝔸f E)ˣ) (η : unitary (𝔸f E)) :
    gradedLatticeBasis ((Equiv.sumCongr f (Equiv.refl _)).trans e) a S.piN η S.defectIdele =
      (Unitary.toUnits η •
          (toBesselH 𝔰 (S.N : 𝔸f E) (scalarFin 𝔰.κ η)⁻¹).1 *
        S.latticeBasis).1 := by
  let u : 𝔸f E := η.1
  have h_diag_val : S.defectDiag.val = diagonal (fun i : 𝔰.BesselIndex ↦ match i with
      | .inl a => (S.defectIdele ^ (𝔰.ϱ - a.val : ℕ)).val
      | .inr (.inl _) => (1 : 𝔸f E)
      | .inr (.inr a) => ((S.defectIdele ^ (𝔰.ϱ - a.val : ℕ))⁻¹).val) := by
    ext i j
    rcases i with a | (a | a) | a <;> rcases j with b | (b | b) | b <;>
      simp [Filling.defectDiag, diagGL, diagonal_apply]
  -- `u⁻¹ = star u` multiplies only the `X₀` rows of the lattice basis, while `defectDiag` scales
  -- the string rows by `β^(ϱ-a)` and `β^(-(ϱ-a))`.
  have h_prod :
      (toBesselH 𝔰 (S.N : 𝔸f E) (scalarFin 𝔰.κ η)⁻¹).1.1 *
          S.latticeBasis.1 =
        fromBlocks (diagonal fun a : Fin 𝔰.ϱ ↦ (S.defectIdele ^ (𝔰.ϱ - a.val)).val)
          0 0 (fromBlocks
            (fromBlocks (star u • Filling.scaleAt (star S.piN⁻¹.1) 𝔰.k₀) 0
              (of fun (_ : Unit) (j : 𝔰.κ) ↦
                if j = 𝔰.k₀ then (S.piN * star S.piN)⁻¹.1 else 0) 1)
            0 0 (diagonal fun a : Fin 𝔰.ϱ ↦ ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹).val)) := by
    have h_embed (a : Gf E 𝔰.κ) : (toBesselH 𝔰 (S.N : 𝔸f E) a).1.1 =
        fromBlocks 1 0 0 (fromBlocks (fromBlocks a.1.1 0 0 1) 0 0 1) := rfl
    have h_diag_blk : S.defectDiag.val =
        fromBlocks (diagonal fun a : Fin 𝔰.ϱ ↦ (S.defectIdele ^ (𝔰.ϱ - a.val)).val)
          0 0 (fromBlocks 1 0 0
            (diagonal fun a : Fin 𝔰.ϱ ↦ ((S.defectIdele ^ (𝔰.ϱ - a.val))⁻¹).val)) := by
      rw [h_diag_val]
      ext (a | (a | a) | a) (b | (b | b) | b) <;>
        simp [diagonal_apply, Matrix.one_apply]
    change (toBesselH 𝔰 (S.N : 𝔸f E) (scalarFin 𝔰.κ η)⁻¹).1.1 *
        (S.defectDiag.val * (besselLatticeBasis 𝔰 S.piN).1) = _
    rw [h_embed, h_diag_blk, ← map_inv]
    simp [u, besselLatticeBasis, fromBlocks_multiply, scalarFin,
      ← Unitary.star_eq_inv, smul_eq_diagonal_mul]
  have h_unit (c : 𝔸f E) : u * (star u * c) = c := by simp [u, ← mul_assoc]
  have h_exp_lt (a : Fin 𝔰.ϱ) :
      ((S.defectIdele ^ stringDefectExp (2 * 𝔰.ϱ + 1) ⟨a.val, by omega⟩)⁻¹ : (𝔸f E)ˣ).val =
        S.defectIdele.val ^ (𝔰.ϱ - a.val) := by
    have ha : a.val < 𝔰.ϱ := a.is_lt
    have he : stringDefectExp (2 * 𝔰.ϱ + 1) ⟨a.val, by omega⟩ = -((𝔰.ϱ - a.val : ℕ) : ℤ) := by
      simp only [stringDefectExp]
      have hlt : 2 * a.val < 2 * 𝔰.ϱ + 1 := by omega
      simp only [hlt, ↓reduceIte]
      omega
    rw [he, _root_.zpow_neg, inv_inv, zpow_natCast, Units.val_pow_eq_pow_val]
  have h_exp_mid :
      ((S.defectIdele ^ stringDefectExp (2 * 𝔰.ϱ + 1) ⟨𝔰.ϱ, by omega⟩)⁻¹ : (𝔸f E)ˣ).val = 1 := by
    have he : stringDefectExp (2 * 𝔰.ϱ + 1) ⟨𝔰.ϱ, by omega⟩ = 0 := by
      simp only [stringDefectExp]
      have hlt : 2 * 𝔰.ϱ < 2 * 𝔰.ϱ + 1 := by omega
      simp only [hlt, ↓reduceIte]
      omega
    rw [he, zpow_zero, inv_one, Units.val_one]
  have h_exp_gt (a : Fin 𝔰.ϱ) :
      ((S.defectIdele ^ stringDefectExp (2 * 𝔰.ϱ + 1) ⟨2 * 𝔰.ϱ - a.val, by omega⟩)⁻¹ : (𝔸f E)ˣ).val =
        (S.defectIdele⁻¹ : (𝔸f E)ˣ).val ^ (𝔰.ϱ - a.val) := by
    have ha : a.val < 𝔰.ϱ := a.is_lt
    have he : stringDefectExp (2 * 𝔰.ϱ + 1) ⟨2 * 𝔰.ϱ - a.val, by omega⟩ = ((𝔰.ϱ - a.val : ℕ) : ℤ) := by
      simp only [stringDefectExp]
      have hge : ¬ 2 * (2 * 𝔰.ϱ - a.val) < 2 * 𝔰.ϱ + 1 := by omega
      simp only [hge, ↓reduceIte]
      omega
    rw [he, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [Units.val_mul, Units.val_smul, smul_mul_assoc, h_prod]
  -- Compare the entries: equal indices give the scalars, by `h_unit` and `h_exp_*`.
  have zero_row (g : Unit → 𝔸f E) (i : 𝔰.κ) : ((0 : X → 𝔸f E) ⊕ᵥ g) (f.symm i) =
      if i = 𝔰.k₀ then g () else 0 := by
    obtain ⟨i,rfl⟩ := f.surjective i
    cases i <;> simp [← hf]
  have one_row (g : Unit → 𝔸f E) (i : 𝔰.κ) : ((1 : X → 𝔸f E) ⊕ᵥ g) (f.symm i) =
      if i = 𝔰.k₀ then g () else 1 := by
    obtain ⟨i,rfl⟩ := f.surjective i
    cases i <;> simp [← hf]
  simp [zero_row, one_row, u, h_unit, ← ext_iff, ha, hx, hz, hb, gradedLatticeBasis, diagonal_apply, smul_def,
    fromBlocks_smul, Fin.ext_iff, Fin.val_rev, h_exp_lt, h_exp_mid, h_exp_gt]
  and_intros <;> grind

end Colmez.RankFilling
