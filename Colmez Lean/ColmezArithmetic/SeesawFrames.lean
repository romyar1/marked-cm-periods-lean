import ColmezArithmetic.SeesawProjection
import Lib.Weil.MixedModel.AdaptedSplitting

/-!
# Integral lifts and the projection of translated vacua

We use the finite matrices of a Witt splitting and an integral lift of
a unitary change of basis in its middle space. The character argument
of `integral_zeroTerm_support` gives an integral correction for any
inserted real vector. Projecting the corrected point and then discarding
the correction contributes only a root of unity.

The geometric input and projection formula are those of Axiom Math,
`New.UpperBound.Seesaw.EdgePairEvaluation`, §FiniteZeroTerm. Here the
translation argument is carried out before choosing a real vacuum.
-/

noncomputable section

open New New.Space New.Space.Splitting New.stdLattice New.WeilData Fock Matrix Prod

namespace Colmez.Seesaw

variable {E n m p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {s : n → ℤˣ} {s₀ : m → ℤˣ} {V : Space E n s} {W : Space E m s₀}
    (D : V.Splitting W p)

/-- The embedding of the remaining space at the finite places. -/
abbrev midFrame := D.iAdelic.map snd

/-- The isotropic frame at the finite places. -/
abbrev nullFrame := D.kAdelic.map snd

/-- The orthogonal projection matrix in the finite coordinates. -/
theorem midFrame_adjoint : (midFrame D)ᴴ = D.iCoord.map snd := by
  ext
  simp [midFrame, iCoord, stdForm]

theorem nullFrame_adjoint : (nullFrame D)ᴴ = D.lCoord.map snd := by
  ext
  simp [nullFrame, lCoord, stdForm]

theorem midFrame_isometry : (midFrame D)ᴴ * midFrame D = 1 := by
  rw [midFrame_adjoint]
  simp [midFrame, ← RingHom.coe_snd, ← Matrix.map_mul]

theorem midFrame_orthogonal : (midFrame D)ᴴ * nullFrame D = 0 := by
  rw [midFrame_adjoint]
  simp [nullFrame, ← RingHom.coe_snd, ← Matrix.map_mul]

/-- In the orthogonal complement of the isotropic frame, the middle
coordinate is obtained by applying the adjoint of the embedding. -/
theorem split_orthogonal {z : n → 𝔸f E} (hz : (nullFrame D)ᴴ *ᵥ z = 0) :
    ∃ b : p → 𝔸f E, z = nullFrame D *ᵥ b + midFrame D *ᵥ (midFrame D)ᴴ *ᵥ z := by
  refine ⟨D.kCoord.map snd *ᵥ z, ?_⟩
  rw [nullFrame_adjoint] at hz
  rw [midFrame_adjoint]
  let S : 𝔸 E →+* 𝔸f E := RingHom.snd _ _
  have h := congrArg (fun A : Matrix n n (𝔸 E) ↦ A.map S *ᵥ z) D.sum_frame_mul_coord_eq_one
  simp only [Matrix.map_add S (map_add S), Matrix.map_one S (map_zero S) (map_one S),
    Matrix.map_mul, add_mulVec, ← mulVec_mulVec, one_mulVec] at h
  change D.lCoord.map S *ᵥ z = 0 at hz
  rw [hz, mulVec_zero, add_zero] at h
  exact h.symm

variable (g : Gf E m) (C : Matrix p m (𝔸f E))

/-- A lift of the changed frame, with an arbitrary isotropic correction. -/
def frameLift : Matrix n m (𝔸f E) :=
  midFrame D * g.val.val + nullFrame D * C

/-- The adjoint of the integral lift gives the same projection on
the orthogonal complement. -/
theorem frameLift_project {z : n → 𝔸f E} (hz : (nullFrame D)ᴴ *ᵥ z = 0) :
    g.val.val *ᵥ (frameLift D g C)ᴴ *ᵥ z = (midFrame D)ᴴ *ᵥ z := by
  simp only [frameLift, conjTranspose_add, conjTranspose_mul, add_mulVec, ← mulVec_mulVec,
    hz, mulVec_zero, add_zero]
  rw [← U.inv_val_eq_conjTranspose, mulVec_mulVec]
  simp

variable [WeilData E] (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s)))

/-- Insert a real vector before taking the adelic zero term. -/
def insertZero : 𝒮 V →L[ℂ] 𝒮 W := D.zeroTerm ∘L V.integrated v

/-- Translation along the middle frame acts on the target. -/
theorem insertZero_mid (w : m → 𝔸f E) (f : 𝒮 V) :
    insertZero D v (V.finHeisenbergOp (midFrame D *ᵥ w) f) =
      W.finHeisenbergOp w (insertZero D v f) := by
  have hχ : semichar (midFrame D *ᵥ w) = semichar w := by
    rw [semichar, semichar, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      midFrame_isometry, one_mulVec]
  change D.zeroTerm (V.integrated v (V.finHeisenbergOp _ f)) =
    W.finHeisenbergOp w (D.zeroTerm (V.integrated v f))
  rw [integrated_finHeisenbergOp, finHeisenbergOp, finHeisenbergOp]
  simp only [_root_.smul_apply, hχ, map_smul, midFrame, ← mulVec_finVec,
    zeroTerm_rho_iAdelic]

/-- The isotropic component vanishes in the projection without
contributing a phase, by orthogonality. -/
theorem insertZero_frame (b : p → 𝔸f E) (w : m → 𝔸f E) (f : 𝒮 V) :
    insertZero D v (V.finHeisenbergOp (nullFrame D *ᵥ b + midFrame D *ᵥ w) f) =
      W.finHeisenbergOp w (insertZero D v f) := by
  have h : star (midFrame D *ᵥ w) ⬝ᵥ (nullFrame D *ᵥ b) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, midFrame_orthogonal,
      zero_mulVec, dotProduct_zero]
  have he := V.finHeisenbergOp_finHeisenbergOp (nullFrame D *ᵥ b) (midFrame D *ᵥ w) f
  simp only [h, mul_zero, AddChar.map_zero_eq_one, one_smul] at he
  rw [← he, ← insertZero_mid]
  exact integral_zeroTerm_frame D v b _

/-- Integral lifts give a lattice of periods in the projected space. -/
theorem insertZero_period (hB : IsIntMatrix (Ô E) (frameLift D g C))
    {t : m → 𝔸f E} (ht : t ∈ stdLattice E m) :
    W.finHeisenbergOp (g.val.val *ᵥ t) (insertZero D v V.vacElem) =
      insertZero D v V.vacElem := by
  have h := hB.mulVec ht
  rw [frameLift, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, add_comm] at h
  rw [← insertZero_frame D v (C *ᵥ t), finHeisenbergOp_vacElem h]

/-- Projection of a translated vacuum. The point in the conclusion
is the adjoint projection of the original displacement. Its integral
correction has disappeared by the period law. -/
theorem insertZero_translate (hB : IsIntMatrix (Ô E) (frameLift D g C)) (z : n → 𝔸f E) :
    insertZero D v (V.finHeisenbergOp z V.vacElem) = 0 ∨
    ∃ ξ : ℂ, IsOfFinOrder ξ ∧ insertZero D v (V.finHeisenbergOp z V.vacElem) =
      ξ • W.finHeisenbergOp (g.val.val *ᵥ (frameLift D g C)ᴴ *ᵥ z) (insertZero D v V.vacElem) := by
  by_cases he : insertZero D v (V.finHeisenbergOp z V.vacElem) = 0
  · exact Or.inl he
  obtain ⟨l, hl, horth⟩ : ∃ l ∈ stdLattice E n, (nullFrame D)ᴴ *ᵥ (z-l) = 0 := by
    simpa only [one_mulVec] using integral_zeroTerm_support D v 1 1 (by simp)
      (f := V.vacElem) (fun t ht ↦ by rw [one_mulVec, finHeisenbergOp_vacElem ht]) (z := z) he
  obtain ⟨b, hb⟩ := split_orthogonal D horth
  have hred : insertZero D v (V.finHeisenbergOp (z-l) V.vacElem) =
      W.finHeisenbergOp ((midFrame D)ᴴ *ᵥ (z-l)) (insertZero D v V.vacElem) := by
    conv_lhs => rw [hb]
    exact insertZero_frame D v b _ _
  let t := g.val.val *ᵥ (frameLift D g C)ᴴ *ᵥ l
  have hper : W.finHeisenbergOp t (insertZero D v V.vacElem) = insertZero D v V.vacElem :=
    insertZero_period D g C v hB (hB.conjTranspose.mulVec hl)
  have h₁ := V.finHeisenbergOp_finHeisenbergOp z (-l) V.vacElem
  rw [finHeisenbergOp_vacElem (neg_mem hl), ← sub_eq_add_neg] at h₁
  have h₂ := W.finHeisenbergOp_finHeisenbergOp ((midFrame D)ᴴ *ᵥ (z-l)) t
    (insertZero D v V.vacElem)
  have hsum : (midFrame D)ᴴ *ᵥ (z-l) + t = g.val.val *ᵥ (frameLift D g C)ᴴ *ᵥ z := by
    rw [← frameLift_project D g C horth]
    unfold t
    rw [← mulVec_add, ← mulVec_add, sub_add_cancel]
  rw [hper, hsum] at h₂
  right
  rw [h₁, map_smul, hred, h₂, smul_smul]
  refine ⟨_, ?_, rfl⟩
  exact (isOfFinOrder_ψf _).mul (isOfFinOrder_ψf _)

end Colmez.Seesaw
