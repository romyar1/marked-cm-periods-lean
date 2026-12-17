import ColmezArithmetic.FixedBiform

/-!
# Diagonal block restrictions of a fixed-prime frame

The cube identity gives additivity modulo integral units for each
argument of the mixed factor. Adjunction is applied to one pair at
a time and only the first block of a pair is charged.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset

variable {σ K A : Type} [DecidableEq A] [NormedField K] [IsUltrametricDist K]
    {F : MvPowerSeries σ K} (b : σ → A) (i j : A) {u : σ → K} {t : K}

def axis (a : K) (v : σ) : K := if b v = i then a else 0

def weight (v : σ) : ℕ := if b v = i then 1 else 0

omit [IsUltrametricDist K] in
theorem axis_bounded {a : K} (ha : ‖a‖ ≤ 1) : Bounded (axis b i a) := by
  intro v
  unfold axis
  split <;> simp [ha]

omit [IsUltrametricDist K] in
theorem axis_add (x y : K) : axis b i (x + y) = axis b i x + axis b i y := by
  ext v; by_cases h : b v = i <;> simp [axis,h]

omit [IsUltrametricDist K] in
theorem biform_axis_scale (hF : F.constantCoeff = 1) (hij : i ≠ j) (x : K) :
    scale (weight b i) x (biform F (axis b i 1) (axis b j 1)) =
      biform F (axis b i x) (axis b j 1) := by
  rw [scale, rescale_biform _ _ hF]
  congr 1
  · ext v; by_cases h : b v = i <;> simp [axis,weight,h]
  · ext v
    by_cases h : b v = i
    · simp [axis,h,hij]
    · simp [weight,h]

omit [IsUltrametricDist K] in
theorem Cube.block_add (hF : F.constantCoeff = 1) (h : Cube F) (hij : i ≠ j) :
    BlockAdd (weight b i) (biform F (axis b i 1) (axis b j 1)) := by
  intro x y hx hy
  simp only [biform_axis_scale b i j hF hij, axis_add]
  exact h _ _ _ (axis_bounded b i hx) (axis_bounded b i hy) (axis_bounded b j (by simp))

/-- The required real adjunction for two distinct blocks, together
with a lower bound on the distance of the conjugate values. -/
def Adjunction (F : MvPowerSeries σ K) (t : K) : Prop :=
  ∃ x y : K, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖t‖ ≤ ‖x - y‖ ∧
    Equivalent (biform F (axis b i x) (axis b j 1)) (biform F (axis b i 1) (axis b j y))

theorem Cube.pair [DecidableEq σ] (hF : F.constantCoeff = 1) (h : Cube F)
    (hij : i ≠ j) (p : ℕ) (hp : 0 < p) (hp₀ : 0 < ‖(p : K)‖) (hp₁ : ‖(p : K)‖ < 1)
    (htp : ‖t‖ ≤ ‖(p : K)‖) (hadj : Adjunction b i j F t)
    (hu : Bounded u) (hui : ∀ v, b v = i → ‖u v‖ ≤ ‖t‖) :
    Integral (rescale u (biform F (axis b i 1) (axis b j 1))) := by
  obtain ⟨x,y,hx,hy,hd,he⟩ := hadj
  have hr := h.block_add b i j hF hij
  have hs := h.block_add b j i hF hij.symm
  rw [biform_comm F (axis b j 1)] at hs
  have h' : Equivalent
      (scale (weight b i) x (biform F (axis b i 1) (axis b j 1)))
      (scale (weight b j) y (biform F (axis b i 1) (axis b j 1))) := by
    rw [biform_axis_scale b i j hF hij, biform_comm F (axis b i 1),
      biform_axis_scale b j i hF hij.symm, biform_comm F (axis b j y)]
    exact he
  have hh := hr.mixed hs (biform_origin _ _ hF) p hp hp₀ hp₁ htp hd hx hy h'
  refine Integral.rescale_le hh ?_
  intro v
  by_cases hv : b v = i
  · simpa [weight,hv] using hui v hv
  · simpa [weight,hv] using hu v

end Colmez.Local.Fixed
