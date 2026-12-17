import ColmezArithmetic.RankStageTensor
import ColmezArithmetic.RankRowScales
import ColmezArithmetic.RankTranslations
import ColmezArithmetic.SeesawScalars

/-!
# Residue scalars on the actual marked upper kernels

The two rank twists on every edge are unramified at the terminal
primes. Simultaneous scaling therefore fixes the entire finite
representation, so kernel equivariance transports the source scaling
through the edge for arbitrary finite data.
-/
noncomputable section
open New New.Space New.Kernel NumberField SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankScalar Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ)

abbrev upperEdge (r : ℕ) := s.upperKernels hx l (s.levels hx l hc) (s.branch hx l hc)
    (s.characters hx l hc).u M B g σ₀ r

abbrev upperForms (r : ℕ) := AlgForm (Rows x r) (s.diagram hx).input ((s.diagram hx).sourceTwist r)

abbrev upperUnit (r : ℕ) (w : FinPlace s.L) :=
  scalarFin (Rows x r) (s.residueScalar l (s.branch hx l hc).z (s.branch hx l hc).norm w)

abbrev upperTranslate (r : ℕ) (w : FinPlace s.L) : Module.End ℂ (s.upperForms hx r) :=
  algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist r) (s.upperUnit hx l hc r w)

omit [WeilData s.L] in
theorem terminal_away (w : FinPlace s.L) (hw : w ∈ s.rowPlaces hx l hc) :
    w ∉ (s.characters hx l hc).𝔪.places ∧ star w ∉ (s.characters hx l hc).𝔪.places := by
  have off (v : FinPlace s.L) (hv : (l.N : 𝓞 s.L) ∈ v.asIdeal) :
      v ∉ (s.characters hx l hc).𝔪.places := by
    change ¬ (s.characters hx l hc).𝔪.ideal ≤ v.asIdeal
    rw [(s.characters hx l hc).ideal,Ideal.span_singleton_le_iff_mem]
    exact s.aux_away_terminal l _ (s.branch hx l hc).aux_norm v hv
  have hp := (mem_finPlacesAbove_iff l.terminal.prime).mp (Finset.mem_filter.mp hw).1
  exact ⟨off w hp, off (star w) (by simpa [mem_star_place] using hp)⟩

set_option maxHeartbeats 900000 in
theorem upperEdge_diagonal (r : ℕ) (hr : r < m x) (w : FinPlace s.L)
    (hw : w ∈ s.rowPlaces hx l hc) (Φ : (s.arrowSpace r).finitePart) :
    (s.upperEdge hx l hc M B g σ₀ r).ω (s.upperUnit hx l hc r w, s.upperUnit hx l hc (r+1) w) Φ =
      Φ := by
  let C := s.characters hx l hc
  obtain ⟨h₁,h₂⟩ := s.terminal_away hx l hc w hw
  obtain ⟨hi,hs⟩ := s.residueScalar_support l _ (s.branch hx l hc).norm w hw
  have hw' : w.IsSplit := fun h ↦ (s.row_split hx l hc).star_notMem w hw (h.symm ▸ hw)
  have ha := (s.arrow_source hx C.u r).charUnramifiedAt
    (C.u.off_pow _ w h₁) (C.u.off_pow _ (star w) h₂)
  have hb := (s.arrow_target hx C.u r).charUnramifiedAt
    (C.u.off_pow _ w h₁) (C.u.off_pow _ (star w) h₂)
  rw [upperEdge, upperKernels, dite_eq_left hr]
  exact Subtype.ext (diagonal_scaling (stdSpace s.L (Rows x r)) (stdSpace s.L (Rows x (r+1)))
    hw' hi hs ha hb Φ.val)

set_option maxHeartbeats 700000 in
theorem upperEdge_translate (r : ℕ) (hr : r < m x) (w : FinPlace s.L)
    (hw : w ∈ s.rowPlaces hx l hc) (Φ : (s.arrowSpace r).finitePart) (φ : s.upperForms hx r) :
    (s.upperEdge hx l hc M B g σ₀ r).lift Φ (s.upperTranslate hx l hc r w φ) =
      s.upperTranslate hx l hc (r+1) w ((s.upperEdge hx l hc M B g σ₀ r).lift Φ φ) := by
  have h := (s.upperEdge hx l hc M B g σ₀ r).lift_equivariant
    (s.upperUnit hx l hc r w) (s.upperUnit hx l hc (r+1) w) Φ φ
  rw [s.upperEdge_diagonal hx l hc M B g σ₀ r hr w hw Φ] at h
  exact h

end Colmez.ChosenBottom.Stage
