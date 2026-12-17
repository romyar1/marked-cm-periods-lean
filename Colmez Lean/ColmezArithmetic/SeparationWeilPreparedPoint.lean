import ColmezArithmetic.SeparationWeilFirstPoint
import ColmezArithmetic.SeparationWeilPreparation

/-!
# Reading the original point through the integral model
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} (s : a.Stage x)
    (M : MarkedSplitting ω j τ s.field)
    [W : WeilData s.L]

abbrev WeilPrepared :=
  @PairedModel.Preparation s.L M.M (inferInstance : Field s.L) (inferInstance : CMType s.L)
    W _ _ (ω.comp M.ι) (s.field.induce S)

variable (P : s.WeilPrepared M)

instance WeilPrepared.numberField : NumberField P.T := P.fieldT
instance WeilPrepared.abelianQ : IsAbelianScheme P.Q := PairedModel.Preparation.abelianQ P
instance WeilPrepared.actionQ : ModuleObj (𝓞 s.L) P.Q := PairedModel.Preparation.actionQ P
instance WeilPrepared.abelianA : IsAbelianScheme P.A := PairedModel.Preparation.abelianA P
instance WeilPrepared.actionA : ModuleObj (𝓞 s.L) P.A := PairedModel.Preparation.actionA P
instance WeilPrepared.finiteI : Fintype P.I := PairedModel.Preparation.finiteI P

variable (D : PairedModel.Data (ω.comp M.ι) (s.field.induce S) P.ψ P.A)

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
theorem prepared_projection (hu : (D.first P.T.val.toRingHom).u = P.U.u)
    (hv : (D.second P.T.val.toRingHom).u = P.U.u) :
    ∀ z, atGeneric (O := ℂ) P.u.expMap z ≫ P.fibre.p.left =
      (s.firstPoint M D.model D.fock P.T.val.toRingHom D.eigen z).left := by
  apply s.paired_projection M D (hu.trans hv.symm) P.b P.hb P.u P.fibre.p
  intro z
  rw [hu]
  exact P.proj z

end Colmez.ChosenBottom.Stage
