import ColmezArithmetic.FixedComparisons

/-!
# The fixed-prime disc from geometric inputs at the original Cartier radii
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance fixedGeometryPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open MvPowerSeries Local.Fixed

local notation "Freal" => maximalRealSubfield a.F

variable {σ : Type} (b : σ → InfinitePlace a.F) (F : MvPowerSeries σ ℂ_[p.val])

/-- Finite theta expansions on the original disc. The normalized
frame and the displacement can vary with both indices. -/
def FixedSections : Prop :=
  ∃ (n k : ℕ) (w : Fin n → valRingCp p.val) (V : Fin n → Fin k → MvPowerSeries σ ℂ_[p.val]),
    F = ∑ i, C (w i : ℂ_[p.val]) * ∏ j, V i j ∧
    ∀ i j, ∃ (d : ℕ) (U : MvPowerSeries σ ℂ_[p.val]) (f : MvPowerSeries σ (valRingCp p.val)),
      p.val.Coprime d ∧ s.FixedComparisons M B p ι b U ∧
      rescale (fun _ => (d : ℂ_[p.val])) (V i j) = U ^ (d ^ 2) * seriesToCp f

omit [IsGalois ℚ K] in
theorem expansion_of_fixedSections (hp : p.val ∣ a.Q) (h : s.FixedSections M B p ι b F)
    {t : ℂ_[p.val]} (ht : ‖t‖ ≤ Real.sqrt ‖(NumberField.discr Freal : ℂ_[p.val])‖) :
    Expansion b (s.bottomBlock s.w) t F := by
  obtain ⟨n,k,w,V,hf,hV⟩ := h
  refine ⟨n,k,w,V,hf,fun i j => ?_⟩
  obtain ⟨d,U,f,hd,hU,he⟩ := hV i j
  exact ⟨d,U,f,hd,s.frame_of_comparisons M B p ι b U hp hU ht,he⟩

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val) (D₀ : Budget a)

/-- Before shrinking the unmarked blocks. No choice of separating
integers, multipliers, or extra radii is required. -/
def FixedGeometry : Prop :=
  ∃ r : I → ℂ_[p.val],
    (∀ i, ‖r i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) ∧
    ∀ j, s.FixedSections M B p ι (fun v : I × L.m × L.n => s.bottomBlock (e v.1))
      (rescale (fun v => r v.1) (L.F j))

omit [DecidableEq I] [IsGalois ℚ K] in
theorem fixedData_of_geometry (hp : p.val ∣ a.Q) (hc : cost Freal p.val ≤ D₀.c p.val)
    (h : s.FixedGeometry M B p ι e L) : s.FixedData M B p ι e L D₀ := by
  obtain ⟨r,hr,hj⟩ := h
  obtain ⟨t,ht,htp,htd⟩ := exists_charge Freal p.val
  refine ⟨r,t,hr,?_,htp,fun j => s.expansion_of_fixedSections M B p ι _ _ hp (hj j) htd⟩
  rw [ht]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (neg_le_neg hc)

omit [IsGalois ℚ K] in
theorem fixedDisc_of_geometry (hp : p.val ∣ a.Q) (hc : cost Freal p.val ≤ D₀.c p.val)
    (h : s.FixedGeometry M B p ι e L) : s.FixedDisc M B p ι e L D₀ :=
  s.fixedDisc_of_data M B p ι e L D₀ (s.fixedData_of_geometry M B p ι e L D₀ hp hc h)

end Colmez.ChosenBottom.Stage
