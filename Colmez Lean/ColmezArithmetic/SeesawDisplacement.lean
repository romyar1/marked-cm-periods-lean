import ColmezArithmetic.SeesawProjection
import Lib.Weil.Periods.ConstantTerm
import Lib.Weil.Periods.Unfolding

/-!
# The negative-degree entries of the string shift

A nonzero constant term detects a finite displacement modulo the
orthogonal of the positive-degree frame. We project this congruence
onto all negative-degree entries in rational coordinates. The resulting
matrix carries the original point lattice into the next one.

The coordinate identities use the same conventions as Axiom Math's
`New.UpperBound.Seesaw.Frequency`. The support argument uses the full
adelic zero term of `SeesawProjection`.
-/

noncomputable section

open New New.Space New.Grading New.Seesaw New.WeilData Matrix Kronecker

namespace Colmez.Seesaw

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
    {V : Space E ι ε} {V' : Space E ι' ε'}

/-- The finite orthogonality condition in a Witt frame, expressed in
the original rational coordinates of the space. -/
theorem projected_frame {p : Type} [Fintype p] [DecidableEq p] (D : V.Splitting V' p)
    {w : ι → 𝔸f E} (hw : (D.kAdelic.map Prod.snd)ᴴ *ᵥ w = 0) :
    (V.J⁻¹ * (D.k * (D.kᴴ * V.J))).map (algebraMap E (𝔸f E)) *ᵥ
      (V.xFin.val *ᵥ w) = 0 := by
  have hk : D.kAdelic.map Prod.snd = V.xFin⁻¹.val * D.k.map (algebraMap E (𝔸f E)) :=
    Matrix.map_mul (f := RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
  have hgram : V.xFin⁻¹.valᴴ * V.xFin⁻¹.val = V.J.map (algebraMap E (𝔸f E)) := by
    simpa only [mul_one] using gram_inv_of_gram_eq V.gram_xFin
  rw [hk, conjTranspose_mul, ← mulVec_mulVec] at hw
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← hgram,
    conjTranspose_map _ fun a ↦ (star_algebraMap_finAdele a).symm]
  simp only [← mulVec_mulVec]
  rw [mulVec_mulVec w, Units.inv_mul, one_mulVec, hw, mulVec_zero, mulVec_zero]

variable [WeilData E]

/-- Lifting the finite dual-lattice congruence through the two frames.
The shift and the integral matrix acquire different idele factors. -/
theorem hom_displacement (x : G E ε) (x' : G E ε') (M : Matrix ι' ι (𝔸 E))
    (l : ι' × ι → 𝔸f E) (d : 𝔸f E) :
    (V.hom V').xFin.val *ᵥ (finCoord (V.homAtPoint V' M) -
      (d • (G.onHom (x, x')).2.val.val) *ᵥ l) =
      matrixToVec ((α : (𝔸f E)ˣ)⁻¹.val • M.map Prod.snd -
        d • ((V'.xFin * x'.2.val).val * vecToMatrix l * (V.xFin * x.2.val)⁻¹.val)) := by
  have hf : (V.hom V').xFin.val = V'.xFin.val ⊗ₖ V.xFin⁻¹.valᵀ := rfl
  have hu (A : Matrix ι' ι (𝔸f E)) : V'.xFin.val * (V'.xFin⁻¹.val * A) = A :=
    by rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [hf, mulVec_sub, smul_mulVec, mulVec_smul, finCoord_homAtPoint, G.onHom_snd]
  simp only [kronecker_mulVec_eq_matrixToVec, vecToMatrix_matrixToVec]
  funext r
  simp [matrixToVec, Matrix.mul_assoc, -coe_units_inv, hu]

variable {X X' : Type} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']
    {s : ℕ} {N : E} {Y : Grading V N X s} {Y' : Grading V' N X' (s-1)}

/-- The displacement before choosing graded representatives. The only
assumptions about the datum are a pure tensor presentation and finite
Heisenberg periods. -/
theorem string_displacement {μ : (n : Type) → [Fintype n] → AutChar E}
    {t : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns ε ε')))}
    {f : 𝒮 (V.hom V')} {x : G E ε} {x' : G E ε'}
    (h : Y.constTermAtStringMap Y' μ ((V.hom V').integrated t f) x x' ≠ 0)
    (b : (𝔸f E)ˣ) (hf : ∀ u ∈ stdLattice E (ι' × ι),
      (V.hom V').finHeisenbergOp (b.val • u) f = f) :
    ∃ W : Matrix ι' ι (𝔸f E), (∀ u ∈ V.lattice x.2, W *ᵥ u ∈ V'.lattice x'.2) ∧
      HasDegreeGe Y'.gradeOf Y.gradeOf 0
        (W - (star b / α).val • (Y.stringMap Y').map Prod.snd) := by
  obtain ⟨m, ε₀, V₀, D, _, hproj, htheta⟩ := Y.exists_splitting_constTerm Y'.gradeOf_stringReversal
  let g := G.onHom (x, x')
  let U := V.hom V'
  let z := V.homAtPoint V' (Y.stringMap Y')
  let F := U.ω (1, g.2) f
  let v := Fock.realWeil (Fock.blockU g.1) t
  have ht : U.ω g (U.integrated t f) = U.integrated v F := by
    simp [omega_integrated, F, v]
  obtain ⟨w, hw⟩ := U.exists_rho_integrated_eq z v
  have hne : D.zeroTerm (U.integrated w (U.finHeisenbergOp (finCoord z) F)) ≠ 0 := by
    rw [← hw, ← ht]
    intro he
    apply h
    unfold U g z at he
    simp [htheta, pairWeil_apply, he]
  have hper (u) (hu : u ∈ stdLattice E (ι' × ι)) :
      U.finHeisenbergOp ((b.val • g.2.val.val) *ᵥ u) F = F := by
    simpa [F, U, omega_finHeisenbergOp, smul_mulVec, mulVec_smul] using
      congrArg (U.ω (1, g.2)) (hf u hu)
  have hdual : (b.val • g.2.val.val) * (star b⁻¹.val • g.2.val.val)ᴴ = 1 := by
    simp [← New.U.inv_val_eq_conjTranspose, smul_smul]
  obtain ⟨l, hl, hl'⟩ := integral_zeroTerm_support D w _ _ hdual hper hne
  let W := (V'.xFin * x'.2.val).val * vecToMatrix l * (V.xFin * x.2.val)⁻¹.val
  have hneg := projected_frame D hl'
  rw [hproj, hom_displacement x x' (Y.stringMap Y') l (star b⁻¹.val)] at hneg
  refine ⟨W, ?_, ?_⟩
  · intro u hu
    unfold W
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mem_lattice]
    exact IsIntMatrix.mulVec (fun p q ↦ hl (p, q)) hu
  intro i j hij
  have hlt : Y'.gradeOf i < Y.gradeOf j := by omega
  have he : (α : (𝔸f E)ˣ)⁻¹.val * (Y.stringMap Y' i j).2 = star b⁻¹.val * W i j := by
    simpa [mulVec_diagonal, mapDegree, hlt, matrixToVec, sub_eq_zero, W] using
      congrFun hneg (i, j)
  simp [div_eq_mul_inv, mul_assoc, he]
  simp [← mul_assoc, ← star_mul]

end Colmez.Seesaw
