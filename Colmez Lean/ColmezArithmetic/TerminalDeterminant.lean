import ColmezArithmetic.TerminalCharacter

/-!
# The determinant contribution to gluing

At the induced place the diagonal is read through its conjugate
inverse. This is why a nonnegative weight w contributes at most N^w.
The component and determinant proofs adapt Axiom Math,
New/UpperBound/Divisibility/SetupAtLevel.lean, lines 200–218, and
ValuationAtLevel.lean, lines 65–97, c578e9b1 (Apache 2.0).
-/
noncomputable section

open New NumberField New.IsSplitLevel New.Space New.Exchange Matrix Finset
open scoped Classical
namespace Colmez.Terminal

variable {E : Type} [Field E] [CMType E] {N : ℕ} [Fact N.Prime]
    (ι : ℂ ≃+* PadicAlgCl N) [Λ : IsSplitLevel (weightPlaces E ι) N]
    (n : Type) [Fintype n] [DecidableEq n] (S : Finset (FinPlace E))

def diagonalPoint : Gf E (n ⊕ Unit) :=
  Λ.terminalEmbed (Λ.diagN n S)

omit Λ in
theorem completed_place (τ : InfinitePlace E) :
    placeOfEmb (weightEmbedding (complexToCp ι) τ) = placeOfEmb (weightEmbedding ι.toRingHom τ) := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext z
  rw [mem_placeOfEmb,mem_placeOfEmb]
  exact iff_of_eq (congrArg (· < (1 : ℝ)) (PadicComplex.norm_extends N (ι (Φ τ (star (z : E))))))

theorem map_diagonal (τ : InfinitePlace E) :
    GeneralLinearGroup.map (adeleExtension (weightEmbedding (complexToCp ι) τ))
      (diagonalPoint ι n S).val =
      diagGL fun i : n ⊕ Unit => if i.isLeft then 1 else
        if placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ S then .mk0 (N : ℂ_[N]) NeZero.out
        else 1 := by
  let w : FinPlace E := placeOfEmb (weightEmbedding (complexToCp ι) τ)
  let φ : LocField w →+* ℂ_[N] :=
    (exists_placeOfEmb_extension (weightEmbedding (complexToCp ι) τ)).choose
  have h_factor (g : Gf E (n ⊕ Unit)) :
      GeneralLinearGroup.map (adeleExtension (weightEmbedding (complexToCp ι) τ)) g.val =
        GeneralLinearGroup.map φ (g.atPlace w) := rfl
  have hw : w ∈ weightPlaces E ι := mem_image.mpr ⟨τ,mem_univ _,(completed_place ι τ).symm⟩
  have h_at : (diagonalPoint ι n S).atPlace w = diagGL fun i : n ⊕ Unit =>
      if i.isLeft then 1 else if w ∈ S then .mk0 (N : LocField w) NeZero.out else 1 :=
    atPlace_terminalEmbed_diagN (n := n) (S := S) (P := weightPlaces E ι) ⟨w,hw⟩
  rw [h_factor,h_at,Units.ext_iff,← completed_place ι τ]
  by_cases hs : placeOfEmb (weightEmbedding (complexToCp ι) τ) ∈ S <;>
    simp [w,hs,apply_ite Units.val,apply_ite φ]

set_option maxHeartbeats 900000 in
theorem norm_edge_le {b w : ℕ} (hw : w ≤ 2 * b) (k : ℕ)
    {μ : AutChar E} {ψ : (p : FinPlace E) → MulChar (ResField p) ℂ}
    (he : μ.HasWeight (fun _ => -(w : ℤ)) ψ) :
    ‖ι (edgeChar μ.baseChange k (Λ.diagN n S))‖ ≤
      ∏ τ : InfinitePlace E, if placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ S then
        (N : ℝ) ^ (2 * b) else 1 := by
  have h_place (τ : InfinitePlace E) :
      ‖adeleExtension ((complexToCp ι).comp (Φ τ)) (G.det (s := 1) (1, diagonalPoint ι n S)).1.2‖ ^
        (w : ℤ) ≤ if placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ S then
          (N : ℝ) ^ (2 * b) else 1 := by
    have h_det : adeleExtension ((complexToCp ι).comp (Φ τ)) (G.det (s := 1) (1,diagonalPoint ι n S)).1.2 =
        ((diagGL fun l : n ⊕ Unit => if l.isLeft then 1 else
          if placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ S then
            .mk0 (N : ℂ_[N]) NeZero.out else 1)⁻¹).1.det := by
      erw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
        ← U.inv_val_eq_conjTranspose,RingHom.map_det]
      exact congrArg (fun g : GL (n ⊕ Unit) (ℂ_[N]) => g⁻¹.1.det) (map_diagonal ι n S τ)
    rw [h_det]
    split
    · grw [← hw] <;> simp [norm_p_eq_inv, NeZero.one_le]
    · simp
  have hdis : Set.IsConjDisjoint (E := E) (weightPlaces E ι) :=
    Set.disjoint_left.mpr fun _ hp => Λ.star_notMem _ hp
  change ‖ι.toRingHom _‖ ≤ _
  grw [norm_edgeChar_diagN_anti (n' := n) bot_le, ← atPlaces_terminalEmbed (diagN ..)]
  suffices ‖ι.toRingHom (μ.baseChange.val
      (detOn (weightPlaces E ι) (diagonalPoint ι n S).val))‖ ≤
      ∏ τ : InfinitePlace E, if placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ S then
        (N : ℝ) ^ (2 * b) else 1 by
    simpa [edgeChar,diagonalPoint,-atPlaces_terminalEmbed,-prod_ite_mem] using this
  rw [← PadicComplex.norm_extends N]
  change ‖complexToCp ι _‖ ≤ _
  erw [he.norm_padic_eq_prod (complexToCp ι) _ (unitary _).one_mem.2,
    ← G.detFin_of_mem_supportedOn (s := 1) hdis (terminalEmbed_mem_supportedOn _)]
  exact prod_le_prod₀ (by simp) fun τ _ => by simpa [diagonalPoint] using h_place τ

end Colmez.Terminal
