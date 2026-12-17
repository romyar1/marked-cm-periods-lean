import Lib.Weil.DualPair.TwoEdges
import Lib.Weil.Unramified.HeckeTransfer
import Lib.Weil.Lift

/-!
# Moving a split scalar through an unrestricted lift

On a definite or indefinite edge, a simultaneous scaling at a split
prime acts trivially on the matrix argument. The two determinant
characters disappear by unramifiedness. Equivariance of the form lift
then moves the scaling of the source to the target.
-/

noncomputable section

open New New.Seesaw New.Space New.G Matrix

namespace Colmez.Seesaw

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
    {w : FinPlace E} {ν : unitary (𝔸f E)}

variable (ι) in
/-- The unit and support tests place the scalar in the split compact. -/
theorem scaling_mem_compact (hi : ν.val ∈ Ô E)
    (hs : ∀ u : FinPlace E, u ≠ w → star u ≠ w → ν.val u = 1) :
    scalarFin ι ν ∈ maxCompactAt ι w := by
  refine ⟨mem_stdLevel.2 fun i j ↦ ?_, Gf.mem_supportedOn.2 fun u hu hu' ↦ Units.ext ?_⟩
  · simp [scalarFin, diagonal_apply, ite_mem, hi]
  · have e : ((scalarFin ι ν).atPlace u).1 = diagonal fun _ : ι ↦ ν.val u := diagonal_map rfl
    rw [e, hs u hu hu']
    exact diagonal_one

variable [WeilData E] (V : Space E ι ε) (V' : Space E ι' ε') {a b : AutChar E}

/-- The simultaneous scaling is the identity in the full Weil
representation. There is no restriction to a particular vacuum. -/
theorem diagonal_scaling (hw : w.IsSplit) (hi : ν.val ∈ Ô E)
    (hs : ∀ u : FinPlace E, u ≠ w → star u ≠ w → ν.val u = 1)
    (ha : CharUnramifiedAt a.baseChange.finPart w)
    (hb : CharUnramifiedAt b.baseChange.finPart w) (Φ : 𝒮 (V.hom V')) :
    pairWeil V V' a b ((1, scalarFin ι ν), 1, scalarFin ι' ν) Φ = Φ := by
  have hd := ha.det_maxCompactAt_eq_one (s := ε') hw (scaling_mem_compact ι' hi hs)
  have hd' := hb.det_maxCompactAt_eq_one (s := ε) hw (scaling_mem_compact ι hi hs)
  simp [pairWeil, G.onHom_scalarFin, Prod.mk_one_one, hd, hd']

/-- Transfer of the scaling across a theta edge with arbitrary datum. -/
theorem translate_lift (hw : w.IsSplit) (hi : ν.val ∈ Ô E)
    (hs : ∀ u : FinPlace E, u ≠ w → star u ≠ w → ν.val u = 1)
    (ha : CharUnramifiedAt a.baseChange.finPart w)
    (hb : CharUnramifiedAt b.baseChange.finPart w) {Φ : 𝒮 (V.hom V')}
    {e : GInf E ε → ℂ} {e' : GInf E ε' → ℂ}
    (hΦ : IsArrow (pairThetaKer V V' a b) e e' Φ) (f : V.Form e) :
    formLift (pairThetaKer V V' a b) e e' Φ (V.formRep e (scalarFin ι ν) f) =
      V'.formRep e' (scalarFin ι' ν) (formLift (pairThetaKer V V' a b) e e' Φ f) := by
  rw [hΦ.formRep_formLift (scalarFin ι ν)]
  exact congrArg (fun Ψ ↦ formLift (pairThetaKer V V' a b) e e' Ψ
    (V.formRep e (scalarFin ι ν) f)) (diagonal_scaling V V' hw hi hs ha hb Φ).symm

/-- A target action on a moved finite datum is tested in the original
level by conjugating at its target point. -/
theorem translate_finite_fixed (a : AutChar E) (Φ : (V.hom V').finitePart)
    (y : Gf E ι) (x k : Gf E ι')
    (h : liftWeilFin a (1, x⁻¹ * (k * x)) Φ = Φ) :
    liftWeilFin a (1, k) (liftWeilFin a (y, x) Φ) = liftWeilFin a (y, x) Φ := by
  have he : (1, k) * (y, x) = (y, x) * (1, x⁻¹ * (k * x)) := by simp
  rw [← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp, h]

end Colmez.Seesaw
