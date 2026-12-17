import ColmezArithmetic.SeparationWeilInverseIdeal
import ColmezArithmetic.MarkedStage
import ColmezArithmetic.SeparationSignTate
import New.Derivatives.Vacuum.RealLatticeAbelianVariety
import Lib.Shimura.IntegralModel.PELDataExistence

/-!
# Projectivity of the marked complex torus

The fixed CM type and the prescribed trace-one element furnish PEL
data of rank one. The denominator criterion identifies the resulting
ideal quotient with the precise lattice selected at the stage.
-/
noncomputable section
open New New.Variety New.Space NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum.Refinement

def ProjectiveTorus (E : Type) [Field E] [CMType E] [WeilData E] : Prop :=
  ∃ (A : Over (Spec (of ℂ))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
    (J : Type) (_ : Finite J) (M : LineBundle A.left J)
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)),
    M.IsProjEmbedding A.hom ∧ M.picClass.ParallelogramLaw ∧
    SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) A.hom ∧
    (∀ (d : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
      u.expMap (fun p => Φ p.1 (d : E) * z p) = d • u.expMap z) ∧
    u.lattice = realLattice E Unit

namespace MarkedWeil
variable {E : Type} [Field E] [CMType E] {r : 𝓞 E} {n : ℕ} (W : MarkedWeil r n)

set_option maxHeartbeats 1400000 in
theorem projective_torus [Nontrivial (InfinitePlace E)] (v : InfinitePlace E) :
    letI := W.data
    ProjectiveTorus E := by
  let := W.data
  let : CMBase E := { toCMType := inferInstance, v₀ := v }
  let β := characteristic E
  have hb : star β = 1 - β := eq_sub_of_add_eq (by rw [add_comm]; exact characteristic_trace E)
  obtain ⟨a,_,hc⟩ := exists_pel_of_traceOne 1 β hb ∅
  obtain ⟨D,hD,_⟩ := hc (a : ℕ) (by exact_mod_cast a.ne_zero) dvd_rfl
  have : Unique D.Index := (hD ▸ (inferInstance : Unique (Fin 1)) : Unique (Fin D.rank))
  obtain ⟨A,hA,hO,M,u,hM,hp,hd,ha,hl⟩ :=
    exists_abelianVariety_realLattice D W.nonzero W.lattice_integral
  exact ⟨A,hA,hO,_,inferInstance,M,u,hM,hp,hd,ha,hl⟩

end MarkedWeil
namespace ChosenBottom.Stage
open Scales
variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
    {η : E →ₐ[ℚ] ℂ} {a : ChosenBottom S η} {x : ℕ} (s : a.Stage x)

theorem projective_torus (hc : D x * A x = T x) :
    letI := s.weil.some.data
    ProjectiveTorus s.L := by
  have hT : 1 < T x := by
    unfold T
    exact (one_lt_pow₀ (show 1 < (3 : ℕ) by decide) (by omega)).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))
  have : Nontrivial (InfinitePlace s.L) :=
    Fintype.one_lt_card_iff_nontrivial.mp (hT.trans_le (s.marks hc).2.1)
  exact s.weil.some.projective_torus s.w

end ChosenBottom.Stage
end Colmez
