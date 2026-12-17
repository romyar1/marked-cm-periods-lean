import ColmezArithmetic.TerminalCharacter

/-!
# The lift law from covariance at the terminal prime

Use the determinant character including its half-norm twist.
Both the integral and the diagonal move come from the same covariance
identity. The integral character calculation adapts Axiom Math,
New/UpperBound/Objects/Columns.lean, lines 361–372, c578e9b1
(Apache 2.0).
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange Matrix SemilocalField
open scoped Classical
namespace Colmez.Terminal
variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {P : Finset (FinPlace E)}

theorem integral_char (χ : HeckeChar E) (hu : ∀ w ∈ P, CharUnramifiedAt χ.finPart w)
    (k : ℕ) (g : GL n (O (F := LocProd P))) : edgeChar χ k (inclGL g) = 1 := by
  have h_unit : ∀ w : P, Valued.v ((g.val.det : LocProd P) w) = 1 :=
    isIntegralUnit_iff_v_eq_one.1 (isIntegralUnit_iff_isUnit.2 g.det.isUnit)
  have h_space (w : P) (u : (LocField w.1)ˣ) (h : Valued.v u.val = 1) :
      χ.finPart (locIdele w.1 u) = 1 := hu _ w.prop u h
  ext
  simp [edgeChar, localChar, g.map_det, norm_locField_eq_q_zpow, h_unit, h_space]

variable (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P))) (π' : Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))
    (L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π')
    (χ : HeckeChar E)

variable {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]

/-- Covariance of the edge lift in adapted bases, evaluated on an
already translated source. It suffices to transform the extensions by
zero of functions of the residue matrix. -/
def Covariant : Prop :=
  ∀ (u : GL (n ⊕ Unit) (LocProd P)) (v : GL (n' ⊕ Unit) (LocProd P))
    (F : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ), (∃ f, F = Λ.liftFn f) → ∀ φ : π,
    π'.ρ v (L F φ) =
      ((edgeChar χ (Fintype.card (n ⊕ Unit)) v : ℂ) /
        (edgeChar χ (Fintype.card (n' ⊕ Unit)) u : ℂ)) •
      L (fun T => F (v⁻¹.val * T * u.val)) (π.ρ u φ)


def edgeRatio (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (P : Finset (FinPlace E)) [Λ' : IsSplitLevel P N] : ℂ :=
  (edgeChar χ (Fintype.card (n' ⊕ Unit)) (Λ'.diagN n P) : ℂ) /
  (edgeChar χ (Fintype.card (n ⊕ Unit)) (Λ'.diagN n' P) : ℂ)

theorem liftLaw_of_covariant (hu : ∀ w ∈ P, CharUnramifiedAt χ.finPart w)
    (hc : Covariant π π' L χ) :
    LiftLaw π π' L (edgeRatio χ n n' P) where
  integral_equivariant a b f φ := by
    have h := hc (inclGL a) (inclGL b)⁻¹ (liftFn f) ⟨f,rfl⟩ φ
    rw [map_inv (edgeChar χ _),integral_char χ hu,integral_char χ hu,inv_inv] at h
    simp only [inv_one,Units.val_one,div_one,one_smul] at h
    rw [liftFn_comp_mul, ← h]
    simp
  diagNInv_lastRowDatum φ := by
    have h := hc diagNInv diagNInv lastRowDatum (by unfold lastRowDatum; exact ⟨_,rfl⟩) φ
    rw [funext lastRowDatum_conj_diagNInv] at h
    simpa only [edgeRatio,diagNInv,map_inv,Units.val_inv_eq_inv_val,inv_div_inv] using h

theorem edgeRatio_norm (ρ : ℂ →+* PadicAlgCl N)
    (h : Fintype.card n ≤ Fintype.card n') :
    ‖ρ (edgeRatio χ n n' P)‖ ≤ 1 := by
  have h' : Fintype.card (n ⊕ Unit) ≤ Fintype.card (n' ⊕ Unit) := by simpa using h
  rw [edgeRatio,map_div₀,norm_div]
  exact div_le_one_of_le₀ (norm_edgeChar_diagN_anti h') (norm_nonneg _)

end Colmez.Terminal
