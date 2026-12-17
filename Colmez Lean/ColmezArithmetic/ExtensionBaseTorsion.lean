/-
The point comparison is adapted from Axiom Math, erh-totally-real,
revision c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0,
lean/New/Derivatives/Vacuum/CMPrimeTorsion.lean, lines 82–127.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.GraphFibre
import Lib.GroupScheme.Raynaud.RationalPeriods

/-!
# The size of geometric CM prime torsion

The rank of the lattice in the given exponential equals the degree of
the CM field. This makes the rational periods one-dimensional over that
field and gives the correct torsion count over any intermediate base.
-/
noncomputable section
open New New.Arakelov New.Variety AlgebraicGeometry CategoryTheory CommRingCat NumberField
open scoped Classical
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L R : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [CommRing R] [Algebra R ℂ] {n : ℕ}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {σ : L →+* ℂ} (U : CMExponential A e σ Λ)

omit [NumberField E] [NumberField L] in
def comparePoints (b : Spec (of R) ⟶ Spec (of (𝓞 L)))
    (hb : specMap (algebraMap R ℂ) ≫ b = complexBase σ) :
    (specOver R ℂ ⟶ (Over.pullback b).obj A) ≃ₗ[𝓞 E] (Over.mk (complexBase σ) ⟶ A) := by
  let T := specOver R ℂ
  let i : (Over.map b).obj T ≅ Over.mk (complexBase σ) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ complexBase σ = specMap (algebraMap R ℂ) ≫ b
      rw [Category.id_comp,hb])
  let base := isGroupBaseChange_counit (A := A) (O := 𝓞 E) b
  refine (base.pointEquiv (T := T)).trans
    { toFun := (i.inv ≫ ·), invFun := (i.hom ≫ ·)
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp
      map_add' := fun _ _ => comp_add .., map_smul' := fun _ _ => ModuleObj.comp_smul .. }

include U in
set_option maxHeartbeats 1400000 in
theorem torsion_count (hd : 2 * n = Module.finrank ℚ E)
    (b : Spec (of R) ⟶ Spec (of (𝓞 L))) (hb : specMap (algebraMap R ℂ) ≫ b = complexBase σ)
    (w : FinPlace E) :
    Nat.card (Submodule.torsionBySet (𝓞 E) (specOver R ℂ ⟶ (Over.pullback b).obj A) w.asIdeal) =
      Fintype.card (𝓞 E ⧸ w.asIdeal) := by
  let base := isGroupBaseChange_counit (A := A) (O := 𝓞 E) (complexBase σ)
  let i := liftBase σ
  let overBase : ComplexPoint (fibre σ A) ≃ₗ[𝓞 E] (Over.mk (complexBase σ) ⟶ A) :=
    base.pointEquiv.trans
      { toFun := (i.hom ≫ ·), invFun := (i.inv ≫ ·)
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp
        map_add' := fun _ _ => comp_add .., map_smul' := fun _ _ => ModuleObj.comp_smul .. }
  let F := (comparePoints (A := A) (E := E) b hb).trans overBase.symm
  let same : Submodule.torsionBySet (𝓞 E) _ w.asIdeal ≃
      Submodule.torsionBySet (𝓞 E) _ w.asIdeal := F.toEquiv.subtypeEquiv fun x => by
    change x ∈ Submodule.torsionBySet (𝓞 E) _ w.asIdeal ↔
      F x ∈ Submodule.torsionBySet (𝓞 E) _ w.asIdeal
    simp only [Submodule.mem_torsionBySet_iff,← map_smul,map_eq_zero_iff F F.injective]
  have rank : Module.finrank ℤ U.uniform.lattice = Module.finrank ℚ E := by
    rw [ZLattice.rank ℝ,finrank_real_of_complex,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin,hd]
  obtain ⟨tor⟩ := U.uniform.nonempty_idealTorsionEquiv rank w.asIdeal w.ne_bot
  exact (Nat.card_congr (same.trans tor.toEquiv)).trans Nat.card_eq_fintype_card

end Colmez.CMExponential
