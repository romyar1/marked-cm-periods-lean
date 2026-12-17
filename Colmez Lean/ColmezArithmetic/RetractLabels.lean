import ColmezArithmetic.ChosenBottom
import ColmezArithmetic.TypeEnumeration
import ColmezArithmetic.Restriction
import SharedLean.CM.Inflation

/-!
# Restriction of the labels of an induced type

The larger type is enumerated in its own splitting field. Every
embedding of the smaller type occurs and the indexing is compatible
with the prescribed inclusion of splitting fields.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez.MarkedSplitting
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {τ : E →ₐ[ℚ] K}
    {F : Overfield ((ω.comp j).comp τ)} (M : MarkedSplitting ω j τ F) (S : EmbeddingType E)

omit [IsGalois ℚ K] in
theorem restricted_mem (b : E →ₐ[ℚ] K) (y : F.L →ₐ[ℚ] M.M)
    (h : y.comp F.incl = M.incl.comp b) :
    y ∈ splitType (ω.comp M.ι) (F.induce S) ↔ b ∈ splitType (ω.comp j) S := by
  change (ω.comp M.ι).comp (y.comp F.incl) ∈ S.val ↔ _
  rw [h]
  change ω.comp ((M.ι.comp M.incl).comp b) ∈ S.val ↔ _
  rw [M.compatible]
  rfl

theorem restricts (y : F.L →ₐ[ℚ] M.M) (hy : y ∈ splitType (ω.comp M.ι) (F.induce S)) :
    ∃ b ∈ splitType (ω.comp j) S, y.comp F.incl = M.incl.comp b := by
  obtain ⟨g,hg⟩ := exists_transport (M.incl.comp τ) (y.comp F.incl)
  let b := (restrictAlong M.incl g).toAlgHom.comp τ
  have hb : y.comp F.incl = M.incl.comp b := by
    rw [← hg]
    exact AlgHom.ext fun x => (restrictAlong_apply M.incl g (τ x)).symm
  exact ⟨b,(M.restricted_mem S b y hb).mp hy,hb⟩

theorem restricted_labels :
    ∃ r : Fin (typeDimension (ω.comp M.ι) (F.induce S)) → Fin (typeDimension (ω.comp j) S),
      Function.Surjective r ∧ ∀ i,
        (typeLabel (ω.comp M.ι) (F.induce S) i).comp F.incl =
          M.incl.comp (typeLabel (ω.comp j) S (r i)) := by
  let a := typeLabel (ω.comp M.ι) (F.induce S)
  let b := typeLabel (ω.comp j) S
  have res (i) : ∃ l, (a i).comp F.incl = M.incl.comp (b l) := by
    have ha : a i ∈ splitType (ω.comp M.ι) (F.induce S) := by
      rw [← typeLabel_range]
      exact ⟨i,rfl⟩
    obtain ⟨z,hz,he⟩ := M.restricts S (a i) ha
    rw [← typeLabel_range] at hz
    obtain ⟨l,rfl⟩ := hz
    exact ⟨l,he⟩
  choose r hr using res
  refine ⟨r,?_,hr⟩
  intro l
  obtain ⟨g,hg⟩ := exists_transport (M.ρ.comp F.incl) (M.incl.comp (b l))
  let y := g.toAlgHom.comp M.ρ
  have e : y.comp F.incl = M.incl.comp (b l) := hg
  have hy : y ∈ splitType (ω.comp M.ι) (F.induce S) :=
    (M.restricted_mem S _ _ e).mpr (by rw [← typeLabel_range]; exact ⟨l,rfl⟩)
  rw [← typeLabel_range] at hy
  obtain ⟨i,hi⟩ := hy
  have H : M.incl.comp (b (r i)) = M.incl.comp (b l) :=
    (hr i).symm.trans ((congrArg (fun z => AlgHom.comp z F.incl) hi).trans e)
  exact ⟨i,typeLabel_injective _ _ (AlgHom.ext fun x => M.incl.injective (AlgHom.congr_fun H x))⟩

end Colmez.MarkedSplitting
