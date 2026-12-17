import ColmezArithmetic.SeesawResidues
import Lib.Adelic.Unitary.CongruenceLevels
import Lib.Weil.DualPair.TwoEdges
import Lib.Weil.Unramified.HeckeTransfer

/-!
# Level invariance of the residue data

An element supported at a split prime disjoint from the modulus and
its conjugate reduces to the identity. Thus an unramified determinant
character gives the full local compact stabilizer of the finite datum.
After a split of the target lattice the conjugated scalar belongs to
this compact.
-/

noncomputable section

open New New.Space New.Seesaw New.G New.Grading Matrix

namespace Colmez.Seesaw

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
    {w : FinPlace E} (𝔪 : Modulus E)

/-- The reduction homomorphism forgets all components away from the
level places. -/
theorem compact_reduction_one (hw : w ∉ 𝔪.places) (hw' : star w ∉ 𝔪.places)
    {k : Gf E ι} (hk : k ∈ maxCompactAt ι w) :
    𝔪.reductionGL (⟨k, hk.1⟩ : stdLevel E ι) = 1 := by
  rw [← map_one (𝔪.reductionGL (n := ι))]
  apply Units.ext
  apply Matrix.ext
  intro i j
  unfold Modulus.reductionGL
  rw [stdLevel.map_apply, stdLevel.map_apply]
  apply 𝔪.reduction_congr
  intro v hv
  have h₁ : v ≠ w := fun he ↦ hw (he ▸ hv)
  have h₂ : star v ≠ w := fun he ↦ hw' (by rwa [← he, star_star])
  have hkv : k.atPlace v = (1 : Gf E ι).atPlace v :=
    (Gf.mem_supportedOn.mp hk.2 v h₁ h₂).trans (map_one _).symm
  exact congrArg (fun g ↦ g.val i j) hkv

variable [WeilData E] (V : Space E ι ε) (V' : Space E ι' ε')
    (Ψ : Matrix ι' ι 𝔪.ResidueRing → ℂ)

/-- On the finite datum the incoming and outgoing levels need only
fix the residue argument and cancel the two determinant characters. -/
theorem residue_pair_fixed (a b : AutChar E) (k : stdLevel E ι) (k' : stdLevel E ι')
    (hdet : a.val (detFin ε' k'.val) = b.val (detFin ε k.val))
    (hΨ : ∀ x, Ψ ((𝔪.reductionGL k')⁻¹.val * x * (𝔪.reductionGL k).val) = Ψ x) :
    pairWeil V V' a b ((1, k.val), 1, k'.val) (vacuumDatum V V' 𝔪 Ψ).val =
      (vacuumDatum V V' 𝔪 Ψ).val := by
  have h := pairWeil_modDatum_stdLevel V V' a b 𝔪 k k' Ψ Fock.vacVector
  rw [hdet, mul_inv_cancel, funext hΨ] at h
  have hv : modDatum V V' 𝔪 Ψ Fock.vacVector = (vacuumDatum V V' 𝔪 Ψ).val :=
    projReal_eq_self_of_mem_finitePart (vacuumDatum V V' 𝔪 Ψ).property
  rw [hv] at h
  simpa using h

/-- The entire target compact at a split prime fixes the residue
datum, without a condition on the residue function. -/
theorem residue_target_fixed {a : AutChar E} (hw : w.IsSplit)
    (h₁ : w ∉ 𝔪.places) (h₂ : star w ∉ 𝔪.places)
    (ha : CharUnramifiedAt (rankTwist a ι).baseChange.finPart w)
    {k : Gf E ι'} (hk : k ∈ maxCompactAt ι' w) :
    liftWeilFin a (1, k) (vacuumDatum V V' 𝔪 Ψ) = vacuumDatum V V' 𝔪 Ψ := by
  apply Subtype.ext
  refine residue_pair_fixed 𝔪 V V' Ψ (rankTwist a ι) (rankTwist a ι') 1 ⟨k, hk.1⟩ ?_ ?_
  · simpa [Prod.mk_one_one] using ha.det_maxCompactAt_eq_one (s := ε') hw hk
  · intro x
    simp [compact_reduction_one 𝔪 h₁ h₂ hk]

/-- A split at an arbitrary last point gives unary invariance of the
translated datum. The preceding finite point is arbitrary as well. -/
theorem split_residue_fixed {X : Type} [Fintype X] [DecidableEq X] {s : ℕ} {N : E}
    {Y' : Grading V' N X s} {x : Gf E ι'} (hsp : Y'.LatticeSplitsAt w x)
    (hw : w.IsSplit) (h₁ : w ∉ 𝔪.places) (h₂ : star w ∉ 𝔪.places)
    {a : AutChar E} (ha : CharUnramifiedAt (rankTwist a ι).baseChange.finPart w)
    {ν : unitary (𝔸f E)} (hi : ν.val ∈ Ô E)
    (hs : ∀ u : FinPlace E, u ≠ w → star u ≠ w → ν.val u = 1) (y : Gf E ι) :
    liftWeilFin a (1, Y'.inclXFin (scalarFin X ν))
      (liftWeilFin a (y, x) (vacuumDatum V V' 𝔪 Ψ)) =
        liftWeilFin a (y, x) (vacuumDatum V V' 𝔪 Ψ) :=
  split_fixes_moved_datum hsp hw hi hs a _ y fun _ ↦ residue_target_fixed 𝔪 V V' Ψ hw h₁ h₂ ha

end Colmez.Seesaw
