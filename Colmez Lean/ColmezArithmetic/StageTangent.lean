import ColmezArithmetic.StageWindow
import ColmezArithmetic.ArchTransport

/-!
# All primitive tangent means in one stage

Complex embeddings of the stage field are lifted through the chosen
splitting field. The original marked type determines the mean at every
long place. At the other places a single sum of absolute values on the
original field bounds all the component terms.
-/
noncomputable section
open NumberField SharedLean.CM New Filter Real Finset
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]

theorem embedding_lift (ι : K →ₐ[ℚ] ℂ) (ρ : E →ₐ[ℚ] K) (σ : E →ₐ[ℚ] ℂ) :
    ∃ φ : E →ₐ[ℚ] K, ι.comp φ = σ := by
  let := ρ.toAlgebra
  let := σ.toAlgebra
  have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq' ρ.comp_algebraMap.symm
  have : IsScalarTower ℚ E ℂ := IsScalarTower.of_algebraMap_eq' σ.comp_algebraMap.symm
  let l : K →ₐ[E] ℂ := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := (embeddingEquiv K ι).surjective (l.restrictScalars ℚ)
  exact ⟨g.toAlgHom.comp ρ, AlgHom.ext fun x =>
    (AlgHom.congr_fun hg (ρ x)).trans (l.commutes x)⟩

theorem CMModel.index_for {ι : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel ι S)
    (ρ : E →ₐ[ℚ] K) {σ : E →ₐ[ℚ] ℂ} (hs : σ ∈ S.val) :
    ∃! i, ι.comp (A.τ i) = σ := by
  obtain ⟨φ, hφ⟩ := embedding_lift ι ρ σ
  have h : φ ∈ Set.range A.τ := by
    rw [A.covers]
    change ι.comp φ ∈ S.val
    rwa [hφ]
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, hφ, fun l hl => A.distinct
    (AlgHom.ext fun x => ι.injective (AlgHom.congr_fun (hl.trans hφ.symm) x))⟩

/-- The differential of a principal polarization on the primitive
tangent axes is a unit. Its phase need not be one. -/
structure CMModel.Fock {ι : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel ι S) where
  z : (A.L →+* ℂ) → Fin A.n → ℂ
  unit : Fin A.n → (𝓞 A.L)ˣ
  pairing : ∀ σ i, ‖z σ i‖ ^ 2 =
    ‖A.C.t σ i‖ * ‖A.D.t σ i‖ * ‖σ (unit i : 𝓞 A.L)‖

omit [IsGalois ℚ K] in
theorem CMModel.Fock.mean {ι : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}
    {A : CMModel ι S} (g : A.Fock) (i : Fin A.n) (M : ℝ) :
    Arch.mean (fun σ => log M + log (‖g.z σ i‖ ^ 2)) = log M + 2 * A.C.part A.D i := by
  have he : Ideal.span {(g.unit i : 𝓞 A.L)} =
      (⊤ : Ideal (𝓞 A.L)).map (algebraMap (𝓞 A.L) (𝓞 A.L)) := by
    rw [Ideal.map_top, Ideal.span_singleton_eq_top]
    exact (g.unit i).isUnit
  have h := Arch.mean_tangent A.C.t A.D.t i (fun σ => A.C.regular σ i)
    (fun σ => A.D.regular σ i) ⊤ _ (g.unit i).ne_zero 1 (by simp) he
    (fun σ => g.z σ i) (fun σ => g.pairing σ i) M
  simpa [HodgeChart.part] using h

variable {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E}
    {τ : E →ₐ[ℚ] K} {F : Overfield ((ω.comp j).comp τ)}

namespace MarkedSplitting
variable (m : MarkedSplitting ω j τ F)
    (B : CMModel (ω.comp m.ι) (F.induce S)) (A : CMModel (ω.comp j) S)

theorem above (i : Fin B.n) :
    ∃ k, (B.τ i).comp F.incl = m.incl.comp (A.τ k) := by
  have h : (ω.comp m.ι).comp ((B.τ i).comp F.incl) ∈ S.val := B.mark i
  obtain ⟨k, hk, -⟩ := A.index_for τ h
  have hc : (ω.comp m.ι).comp m.incl = ω.comp j := congrArg ω.comp m.compatible
  have he := (congrArg (fun ψ : K →ₐ[ℚ] ℂ => ψ.comp (A.τ k)) hc).trans hk
  exact ⟨k, AlgHom.ext fun x => (ω.comp m.ι).injective (AlgHom.congr_fun he.symm x)⟩

variable [IsCMField E]

theorem height_above {P : AbsolutePeriod} (ha : A.Symbols (periodOn P j))
    (hb : B.Symbols (periodOn P m.ι)) {i : Fin B.n} {k : Fin A.n}
    (h : (B.τ i).comp F.incl = m.incl.comp (A.τ k)) :
    2 * B.C.part B.D i = 2 * A.C.part A.D k + log (rootDiscr F.L / rootDiscr E) := by
  let F' : Overfield ((ω.comp j).comp (A.τ k)) :=
    { L := F.L
      incl := F.incl
      lift := (ω.comp m.ι).comp (B.τ i)
      restriction := by
        change (ω.comp m.ι).comp ((B.τ i).comp F.incl) = _
        rw [h]
        exact congrArg (fun z => (ω.comp z).comp (A.τ k)) m.compatible }
  let m' : MarkedSplitting ω j (A.τ k) F' :=
    ⟨m.M, m.incl, m.ι, B.τ i, m.compatible, rfl, h⟩
  have he := m'.height_change B A (k := k) rfl (ha k) h (hb i)
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

end MarkedSplitting
end Colmez
