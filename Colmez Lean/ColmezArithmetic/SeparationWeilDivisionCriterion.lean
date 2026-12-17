/-
The abstract good-reduction statement follows Axiom Math c578e9b1,
New/Derivatives/Vacuum/PhysicalCMCompletedModel.lean, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilTame
import ColmezArithmetic.SeparationWeilCriterion

/-!
# Applying the good reduction criterion to the marked division groups

The only input here is the general theorem for projective abelian
varieties with a potentially unramified division tower. The full order
action, dimension, period lattice and inertia calculation have already
been supplied by the marked complex fibre.
-/
noncomputable section
open New New.Space New.Variety New.ModelDescent NumberField
open CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez

def DivisionCriterion : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {E : Type} [Field E] [NumberField E]
    {X : Over (Spec (of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {C : Over (Spec (of ℂ))} [IsAbelianScheme C] [ModuleObj (𝓞 E) C]
    {p : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X},
    IsGroupBaseChange (R := 𝓞 E) _ p →
    ∀ {I : Type} [Finite I] (L : LineBundle C.left I), L.IsProjEmbedding C.hom →
    ∀ {V : Type} [FinComplexSpace V], Uniformisation C V →
    ∀ {g : ℕ}, SmoothOfRelativeDimension g X.hom → Module.finrank ℂ V = g →
    ∀ [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace}, IsPlaceOver A v →
    (∀ ℓ : ℕ, 0 < ℓ → A.valuation (ℓ : Ω) = 1 →
      ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
        ∀ σ : Gal(Ω/T), σ ∈ inertiaGroup Gal(Ω/T) A →
          ∀ n : ℕ, divisionGalois (O := 𝓞 E) X (ℓ ^ (n + 1)) (σ.restrictScalars K) = 1) →
    HasCompleteGoodModelAt X v

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (of ℂ))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {u : Uniformisation A (InfinitePlace E × Unit → ℂ)}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj A ⟶ X}

set_option maxHeartbeats 1500000 in
theorem marked_completed_of_division (criterion : DivisionCriterion) {J : Type} [Finite J] {N : LineBundle A.left J}
    (emb : N.IsProjEmbedding A.hom) (lat : u.lattice = realLattice E Unit)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z)
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) X.hom)
    (v : FinPlace K) : HasCompleteGoodModelAt X v := by
  let _ := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom.toAlgebra
  have : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  have hv : IsPlaceOver (placeOver v) v := FinPlace.isPlaceOver_placeOver v
  exact criterion hp N emb u dim
    (by simp [Module.finrank_fintype_fun_eq_card]) hv
    (marked_potentially_unramified lat act hp dim hv)

set_option maxHeartbeats 1500000 in
theorem completeCriterion_of_division (criterion : DivisionCriterion) : CompleteCriterion E := by
  intro A _ _ u K _ X _ _ p J _ N emb lat act hp dim v
  exact marked_completed_of_division criterion emb lat act hp dim v

end Colmez
