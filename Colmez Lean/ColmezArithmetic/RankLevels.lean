import Lib.Weil.Seesaw
import Lib.Weil.DualPair.KernelLaws
import Lib.ClassField.HeckeCharacter.TameModulus

/-!
# Principal levels in the triangle of lifts

A principal element fixes the residue argument and the determinant
factor separately. This applies to every finite matrix function and
every real vector. The forward lift ignores principal translations of
the source. Both it and the transposed lift land at principal level.
-/

noncomputable section

open New New.Space New.Exchange NumberField Matrix

namespace Colmez.RankChain

variable {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {s' : m → ℤˣ} (S : Space E n s) (T : Space E m s')
    (𝔪 : Modulus E) {a : ∀ (r : Type) [Fintype r], AutChar E}
    {γ γ' : InfinitePlace E → ℤ} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (ha : (a n).HasWeight γ ψ) (hb : (a m).HasWeight γ' ψ')
    (hψ : ∀ w ∉ 𝔪.places, ψ w = 1) (hψ' : ∀ w ∉ 𝔪.places, ψ' w = 1)
    (Ψ : Matrix m n 𝔪.ResidueRing → ℂ)

include ha hb hψ hψ' in
theorem principal_datum_fixed
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s s'))))
    {k : Gf E n} {k' : Gf E m}
    (hk : k ∈ 𝔪.levelOfSubgroup ⊥) (hk' : k' ∈ 𝔪.levelOfSubgroup ⊥) :
    pairWeil S T (a n) (a m) ((1, k), 1, k') (modDatum S T 𝔪 Ψ v) = modDatum S T 𝔪 Ψ v := by
  obtain ⟨u, hu, rfl⟩ := hk
  obtain ⟨u', hu', rfl⟩ := hk'
  have hr : 𝔪.reductionGL u = 1 := by simpa using hu
  have hr' : 𝔪.reductionGL u' = 1 := by simpa using hu'
  change pairWeil S T (a n) (a m) ((1, u.val), 1, u'.val) (modDatum S T 𝔪 Ψ v) = _
  rw [pairWeil_modDatum_stdLevel S T (a n) (a m) 𝔪 u u']
  simp [ha.apply_det_eq_charOfTamePart hψ u', hb.apply_det_eq_charOfTamePart hψ' u, hr, hr']

variable {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ}
    {P : MvPolynomial (InfinitePlace E × m × n) ℂ}

include ha hb hψ hψ' in
/-- The forward lift has the required principal level and is constant
under principal translation of the source. -/
theorem principal_forward (hd : IsEdgeFamily (fun _ : Unit ↦ a) k k' false P) (x : S.Form (k false)) :
    HasLevel (modLift S T a P Ψ (k false) (k' false) x).val (𝔪.levelOfSubgroup ⊥) ∧
    ∀ u ∈ 𝔪.levelOfSubgroup ⊥,
      modLift S T a P Ψ (k false) (k' false) (S.formRep (k false) u x) =
      modLift S T a P Ψ (k false) (k' false) x := by
  have h (u : Gf E n) (v : Gf E m) (hu : u ∈ 𝔪.levelOfSubgroup ⊥)
      (hv : v ∈ 𝔪.levelOfSubgroup ⊥) :
      T.formRep (k' false) v (modLift S T a P Ψ (k false) (k' false) x) =
        modLift S T a P Ψ (k false) (k' false) (S.formRep (k false) u x) := by
    have hfix := principal_datum_fixed S T 𝔪 (a := a) ha hb hψ hψ' Ψ
      (Fock.polyVector (realSigns E (homSigns s s')) P) hu hv
    exact ((hd.isArrow_lift S T Ψ ()).formRep_formLift u v x).trans
      (congrArg (fun z ↦ formLift (pairThetaKer S T (a n) (a m)) (k false) (k' false) z
        (S.formRep (k false) u x)) hfix)
  constructor
  · intro v hv z
    have hv' := h 1 v (one_mem _) hv
    rw [map_one] at hv'
    exact congrFun (congrArg Subtype.val hv') z
  · intro u hu
    have hu' := h u 1 hu (one_mem _)
    rw [map_one] at hu'
    exact hu'.symm

include ha hb hψ hψ' in
/-- The reverse arrow has principal level for every choice of the
descent datum, including every recursive extension in a row. -/
theorem principal_transposed (hd : IsEdgeFamily (fun _ : Unit ↦ a) k k' true P)
    (x : T.Form (k' false)) :
    HasLevel (modTransposedLift S T a P Ψ (k' false) (k false) x).val (𝔪.levelOfSubgroup ⊥) := by
  intro u hu z
  have hfix := principal_datum_fixed S T 𝔪 (a := a) ha hb hψ hψ' Ψ
    (Fock.polyVector (realSigns E (homSigns s s')) P) hu (one_mem _)
  have h := (hd.isArrow_swap S T Ψ ()).formRep_formLift 1 u x
  rw [map_one] at h
  have he : S.formRep (k false) u (modTransposedLift S T a P Ψ (k' false) (k false) x) =
      modTransposedLift S T a P Ψ (k' false) (k false) x :=
    h.trans (congrArg (fun z ↦ formLift (pairThetaKer S T (a n) (a m)).swap
      (k' false) (k false) z x) hfix)
  exact congrFun (congrArg Subtype.val he) z

end Colmez.RankChain
