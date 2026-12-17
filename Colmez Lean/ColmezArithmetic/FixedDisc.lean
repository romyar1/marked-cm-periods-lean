import ColmezArithmetic.FixedTranslate

/-!
# The modified fixed disc on an actual cyclotomic stage
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Fixed MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val) (D₀ : Budget a)

/-- The blocks are the fibres of the restriction to the bottom field. -/
def bottomBlock (v : InfinitePlace s.L) : InfinitePlace a.F :=
  InfinitePlace.mk ((Φ v).comp (algebraMap a.F s.L))

omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem bottomBlock_source (i : I) (hi : i ∈ s.sources e) :
    s.bottomBlock (e i) = s.bottomBlock s.w := by
  rw [bottomBlock, bottomBlock, (Set.mem_toFinset.mp ((s.mem_sources e i).mp hi)).1]

/-- Coordinates with the Cartier radii, together with the original
theta, cube, adjunction and similitude comparisons. -/
def FixedData : Prop :=
  ∃ (r : I → ℂ_[p.val]) (t : ℂ_[p.val]),
    (∀ i, ‖r i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) ∧
    (p.val : ℝ) ^ (-D₀.c p.val) ≤ ‖t‖ ∧ ‖t‖ ≤ ‖(p.val : ℂ_[p.val])‖ ∧
    ∀ j, Expansion (fun v : I × L.m × L.n => s.bottomBlock (e v.1)) (s.bottomBlock s.w)
      t (rescale (fun v => r v.1) (L.F j))

set_option maxHeartbeats 600000 in
omit [IsGalois ℚ K] in
theorem fixedDisc_of_data (h : s.FixedData M B p ι e L D₀) :
    s.FixedDisc M B p ι e L D₀ := by
  obtain ⟨r,t,hr,ht,htp,hj⟩ := h
  let u : I → ℂ_[p.val] := fun i => if s.bottomBlock (e i) = s.bottomBlock s.w then 1 else t
  have ht₁ : ‖t‖ ≤ 1 := htp.trans (IsUltrametricDist.norm_natCast_le_one _ _)
  have hu : Bounded u := by
    intro i; unfold u; split <;> simp [ht₁]
  refine ⟨fun i => r i * u i, ?_, ?_⟩
  · intro i
    rw [norm_mul, hr, neg_add, Real.rpow_add (by exact_mod_cast p.property.pos)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hi : i ∈ s.sources e
    · simp [hi, u, s.bottomBlock_source e i hi]
    · rw [ite_eq_right hi]
      apply ht.trans
      unfold u
      split <;> simp [ht₁]
  · intro j d _
    have hh := (hj j).integral htp (u := fun v : I × L.m × L.n => u v.1) (fun v => hu v.1)
      (fun v hv => by simp [u,hv])
    rw [rescale_rescale] at hh
    exact mem_valRingCp.mpr (hh d)

end Colmez.ChosenBottom.Stage
