import ColmezArithmetic.CanonicalRatios

/-!
# Reading compatible period coordinates on a smaller splitting field

If every label factors, keep the group schemes, charts, actions,
periods and Betti generators unchanged. Only the names of the labels
and the map from the splitting field are replaced.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {K F E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field F] [NumberField F] [IsGalois ℚ F] [IsCMField F]
    [Field E] [NumberField E] [IsCMField E]
    {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod} {T : EmbeddingType E}
    {j : K →ₐ[ℚ] Qbar}

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 2300000 in
theorem CMCompatibleRatios.of_labels (h : CMCompatibleRatios ω P)
    (φ : F →ₐ[ℚ] K) (B : CMModel (ω.comp j) T)
    (τ : Fin B.n → E →ₐ[ℚ] F) (he : (fun i => φ.comp (τ i)) = B.τ)
    (hc : B.Compatible) (b : B.Betti) (hb : b.IsRational) (i : Fin B.n) :
    ∃ x y, b.Symbol (periodOn P j) i x y ∧ b.OppositeSymbol i x y (periodOn P j) := by
  obtain ⟨L,ψ,n,sz,σ,inj,cov,C,D,hC,hD,pair,g⟩ := B
  change Fin n → E →ₐ[ℚ] F at τ
  change (fun i => φ.comp (τ i)) = σ at he
  subst σ
  have dist : Function.Injective τ := fun _ _ eq => inj (congrArg (φ.comp ·) eq)
  have cover : Set.range τ = splitType (ω.comp (j.comp φ)) T := by
    ext α
    constructor
    · rintro ⟨k,rfl⟩
      have hm : φ.comp (τ k) ∈ splitType (ω.comp j) T := cov ▸ Set.mem_range_self k
      exact hm
    · intro hm
      have hm' : φ.comp α ∈ splitType (ω.comp j) T := hm
      rw [← cov] at hm'
      obtain ⟨k,hk⟩ := hm'
      exact ⟨k,AlgHom.ext fun x => φ.injective (AlgHom.congr_fun hk x)⟩
  let X : CMModel (ω.comp (j.comp φ)) T :=
    { L := L, φ := ψ.comp φ, n := n, size := sz, τ := τ
      distinct := dist, covers := cover, C := C, D := D
      frame := hC, frame' := hD, pair := pair, isogeny := g }
  obtain ⟨h₀,σ₀,hσ,hcoh⟩ := hc
  have hX : X.Compatible := ⟨h₀,σ₀,fun y => hσ (φ y),hcoh⟩
  let d : X.Betti := ⟨b.w,b.z,b.weil⟩
  obtain ⟨x,y,hs,ho⟩ := h (j.comp φ) X hX d hb i
  have hn : periodOn P j 1 = (Real.log (2 * π) : ℂ) := d.normalize i x y hs ho
  have hi := b.symbol_inflation φ d (i := i) (k := i) rfl rfl hs x y
  exact ⟨x,y,hi,b.opposite_of_normalized i hn hi⟩

set_option maxHeartbeats 1300000 in
theorem CMCompatibleRatios.at_model (h : CMCompatibleRatios ω P)
    (B : CMModel (ω.comp j) T) (hc : B.Compatible)
    (b : B.Betti) (hb : b.IsRational) (i : Fin B.n) :
    ∃ x y, b.Symbol (periodOn P j) i x y ∧ b.OppositeSymbol i x y (periodOn P j) := by
  obtain ⟨φ,hφ⟩ := closure_factor (B.τ i) (ω.comp j)
  let τ := fun k => splitMark ((ω.comp j).comp (B.τ k))
  have he : (fun k => φ.comp (τ k)) = B.τ := by
    funext k
    apply AlgHom.ext
    intro x
    apply (ω.comp j).injective
    exact AlgHom.congr_fun hφ (τ k x)
  exact h.of_labels φ B τ he hc b hb i

end Colmez
