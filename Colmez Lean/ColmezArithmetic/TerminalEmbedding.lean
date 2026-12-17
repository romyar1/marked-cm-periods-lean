import ColmezArithmetic.TerminalHalf
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.ClassField.HeckeCharacter.SplitTameCharacters

/-!
# Central scalars in the split local representation

The embedding and its scalar argument adapt lines 152–155, 173–175
and 258–274 of Axiom Math, New/UpperBound/Objects/Columns.lean,
revision c578e9b1 under Apache 2.0. See third_party/erh-totally-real.
Only the split-place components are used here.
-/

noncomputable section
namespace New.IsSplitLevel
open Matrix GeneralLinearGroup Exchange Finset Gf Space Seesaw SemilocalField

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [h : IsSplitLevel P N]

def terminalEmbed : GL n (LocProd P) →* Gf E n :=
  (ofSplitPlaces h.star_notMem).comp (.pi fun w => map (Pi.evalRingHom _ w))

omit [Fact N.Prime] in
lemma terminalEmbed_mem_supportedOn (g : GL n (LocProd P)) : terminalEmbed g ∈ supportedOn n P :=
  ofSplitPlaces_mem_supportedOn star_notMem _

set_option maxHeartbeats 800000 in
lemma terminal_scalar {ν : unitary (𝔸f E)} (w : P)
    (h_int : ν.1 ∈ Ô E) (h_supp : ∀ v : FinPlace E, v ≠ w.1 → star v ≠ w.1 → ν.1 v = 1) :
    ∃ x : (O (F := LocProd P))ˣ, (∀ v : P, v ≠ w → h.reduction x v = 1) ∧
      h.terminalEmbed (inclGL (scalar n x)) = scalarFin n ν := by
  -- `x` is the component of `ν` at `P`; its inverse is the component of `star ν`.
  have h_inv : evalPlaces P ν.1 * evalPlaces P (star ν.1) = 1 := by
    rw [← map_mul, ν.property.right, map_one]
  let x : (O (F := LocProd P))ˣ :=
    .mkOfMulEqOne ⟨_, evalPlaces_mem_O _ h_int⟩ ⟨_, evalPlaces_mem_O _ (star_mem_Ô h_int)⟩
      (Subtype.ext h_inv)
  refine ⟨x, fun v hv ↦ ?_, eq_of_supportedOn (terminalEmbed_mem_supportedOn _) ?_ ?_⟩
  · -- `P` contains no pair of conjugate places, so `v` is neither `w` nor its conjugate.
    have h_one : ν.1 v = 1 := h_supp v (by grind) (by grind [star_notMem])
    have h_residue : residueAt v (x : O (F := LocProd P)) = 1 :=
      (congrArg (IsLocalRing.residue (LocInt v.1)) (Subtype.ext h_one)).trans (map_one _)
    exact (residueEquiv v).map_eq_one_iff.2 h_residue
  · refine Gf.mem_supportedOn.mpr fun u hu hu' => Units.ext ?_
    have he : ((scalarFin n ν).atPlace u).val = diagonal fun _ : n => ν.val u :=
      diagonal_map rfl
    rw [he, h_supp u (fun h => hu (h.symm ▸ w.prop)) (fun h => hu' (h.symm ▸ w.prop))]
    exact diagonal_one
  · intro u hu
    let q : P := ⟨u,hu⟩
    apply Units.ext
    have he : ((scalarFin n ν).atPlace u).val = diagonal fun _ : n => ν.val u :=
      diagonal_map rfl
    rw [he]
    change ((ofSplitPlaces h.star_notMem _).atPlace q.val).val = _
    rw [atPlace_ofSplitPlaces h.star_notMem _ q]
    simp [x,q]

end New.IsSplitLevel
