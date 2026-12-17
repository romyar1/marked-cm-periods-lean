import ColmezArithmetic.SeparationWeilBiextension
import ColmezArithmetic.SeparationWeilDiagonal

/-!
# A marked theta line from one polarized integral line

The original line only needs its complex polarization identities.
Its given neighbourhood of the origin induces a neighbourhood on the
trace-one diagonal, and the theorem of the cube constructs the pairing.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.Poincare
open IntegralSection Refinement
abbrev squareIndex {J : Type} (k : J) := ((k,k),(k,k))

section
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {J : Type} (M : LineBundle A.left J)
    {T : Over S} {O : Type} [Ring O] [ModuleObj O A] (a : O) {k : J}

theorem diagonal_inside (hi : LandsIn (0 : T ⟶ A).left (M.opens k)) :
    LandsIn (0 : T ⟶ A).left ((diagonalLine (associated M) a).opens (squareIndex k)) := by
  refine landsIn_preimage.mpr (landsIn_inf.mpr ⟨landsIn_inf.mpr
    ⟨landsIn_preimage.mpr ?_,landsIn_preimage.mpr ?_⟩,
    landsIn_inf.mpr ⟨landsIn_preimage.mpr ?_,landsIn_preimage.mpr ?_⟩⟩)
  all_goals simp only [← Over.comp_left,comp_add,comp_zero,comp_lift,lift_fst,lift_snd,
    ModuleObj.comp_smul,Category.comp_id,smul_zero,add_zero]
  all_goals exact hi
end

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)
    {J : Type} (M : LineBundle B.A.left J)
    (basis : Module.Basis Unit (𝓞 L) ((diagonalLine (associated M) (characteristic E)).H0 (𝓞 L)))

local notation "D" => ofBasis (diagonalLine (associated M) (characteristic E)) basis

structure Initial (k : J) : Prop where
  polarized : PolarizedClass B σ E M.picClass
  periods : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit
  inside : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left (M.opens k)
  pairing : (bareChart U e i hs D periods).MarkedPairing

variable {U e i hs M basis} {k : J}
set_option maxHeartbeats 1500000 in
theorem Initial.marking (Q : Initial U e i hs M basis k) :
    Marking U e i hs (associated M) basis (squareIndex k) := by
  have hc := bare_covers U e i hs D Q.periods
  let f : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 (Spec (of (𝓞 L)))) :=
    Over.homMk (complexBase σ) (Category.comp_id _)
  have hi := Q.inside.comp f.left
  rw [← Over.comp_left,comp_zero] at hi
  exact ⟨associated_polarization _ M hc Q.polarized,Q.periods,
    diagonal_inside M (characteristic E) hi,Q.pairing⟩

theorem Initial.rigid (Q : Initial U e i hs M basis k) :
    LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left
      ((diagonalLine (associated M) (characteristic E)).opens (squareIndex k)) :=
  diagonal_inside M (characteristic E) Q.inside

end Colmez.Vacuum.Poincare
