import ColmezArithmetic.OrdinaryRosati

/-!
# Ordinary Schur estimates from integral theta-group comparisons
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance smoothPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Ordinary MvPowerSeries

variable {σ I : Type} [Fintype σ] [Fintype I] (v : σ → InfinitePlace s.L)

/-- The frame comparison for each bottom integer uses the actual
two actions of that integer and its Rosati conjugate on the axes. -/
structure SmoothFrame {τ' : Type} [Fintype τ'] (A : Parameters σ τ' p.val)
    (U : MvPowerSeries σ ℂ_[p.val]) : Prop where
  normalized : U.constantCoeff = 1
  cube : ∃ V, A.Comparison V ∧ Cube U V
  inverse : ∃ V, A.Comparison V ∧ Inversion U V
  rosati : ∀ z : 𝓞 s.L, ∃ V, A.Comparison V ∧
    Adjunction U V (fun i => s.valueAt M B p ι (v i) z)
      (fun i => s.dualValueAt M B p ι (v i) z)

omit [IsGalois ℚ K] in
theorem frame_of_rosati (hp : ¬p.val ∣ a.Q)
    {τ' : Type} [Fintype τ'] {A : Parameters σ τ' p.val} {U : MvPowerSeries σ ℂ_[p.val]}
    (h : s.SmoothFrame M B p ι v A U) : FrameData A U := by
  refine ⟨h.normalized, h.cube, h.inverse, fun i j => ?_⟩
  obtain ⟨z, hz⟩ := s.rosati_unit M B p ι hp (v i) (v j)
  obtain ⟨V, hv, hV⟩ := h.rosati z
  exact ⟨_, _, V, hz, hv, hV⟩

/-- A translated section relative to an integral frame. The chart may
depend on the cell and the displacement. The smooth coefficient
is allowed to vanish at the origin. -/
def SmoothSection (F : MvPowerSeries σ ℂ_[p.val]) : Prop :=
  ∃ (τ' : Type) (_ : Fintype τ') (A : Parameters σ τ' p.val)
    (U : MvPowerSeries σ ℂ_[p.val]) (f : MvPowerSeries τ' (valRingCp p.val)),
    s.SmoothFrame M B p ι v A U ∧ F = U * subst A.u (seriesToCp f)

omit [IsGalois ℚ K] in
theorem smooth_section_mem (hp : ¬p.val ∣ a.Q)
    {F : MvPowerSeries σ ℂ_[p.val]} (h : s.SmoothSection M B p ι v F) :
    F ∈ sections σ p.val := by
  obtain ⟨τ', inst, A, U, f, hu, rfl⟩ := h
  exact (sections σ p.val).mul_mem (frame_mem (s.frame_of_rosati M B p ι v hp hu))
    (smooth_mem A ((Local.SmoothChart.mem_iff A.u A.zero).mpr ⟨f, rfl⟩))

/-- Finite products of translated cells with common integral phases
and arbitrary integral expansion coefficients. -/
def SmoothExpansion (F : MvPowerSeries σ ℂ_[p.val]) : Prop :=
  ∃ (n k : ℕ) (w : Fin n → valRingCp p.val) (V : Fin n → Fin k → MvPowerSeries σ ℂ_[p.val]),
    F = ∑ i, C (w i : ℂ_[p.val]) * ∏ j, V i j ∧ ∀ i j, s.SmoothSection M B p ι v (V i j)

omit [IsGalois ℚ K] in
theorem smooth_expansion_mem (hp : ¬p.val ∣ a.Q)
    {F : MvPowerSeries σ ℂ_[p.val]} (h : s.SmoothExpansion M B p ι v F) :
    F ∈ sections σ p.val := by
  obtain ⟨n, k, w, V, rfl, hV⟩ := h
  let A : Parameters σ Unit p.val := ⟨fun _ => 0, by simp, by simp⟩
  apply (sections σ p.val).sum_mem
  intro i _
  apply (sections σ p.val).mul_mem (smooth_mem A
    (Local.SmoothChart.constant _ A.zero (w i).property))
  exact (sections σ p.val).prod_mem fun j _ => s.smooth_section_mem M B p ι v hp (hV i j)

def OrdinaryData (e : I ≃ InfinitePlace s.L) (L : Local.Family I p.val) : Prop :=
  ∀ j, s.SmoothExpansion M B p ι (fun z : I × L.m × L.n => e z.1) (L.F j)

omit [IsGalois ℚ K] in
theorem ordinary_family (hp : ¬p.val ∣ a.Q)
    (e : I ≃ InfinitePlace s.L) (L : Local.Family I p.val)
    (h : s.OrdinaryData M B p ι e L) : L.Ordinary := by
  let := a.t
  have hodd : ¬p.val ∣ 2 := fun hd => hp (hd.trans a.refined.two_dvd)
  exact L.ordinary_of_sections hodd fun j =>
    s.smooth_expansion_mem M B p ι _ hp (h j)

end Colmez.ChosenBottom.Stage
