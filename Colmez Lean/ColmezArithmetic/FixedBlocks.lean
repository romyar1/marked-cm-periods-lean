import ColmezArithmetic.FixedAxes

/-!
# Reassembling the fixed-prime frame

The cube comparison is applied to the restrictions on arbitrary
subsets of blocks. Induction first treats a second difference against
a sum of blocks and then the full series.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset

variable {σ K A : Type} [DecidableEq A] [NormedField K] [IsUltrametricDist K]
    {F : MvPowerSeries σ K} (b : σ → A) {u : σ → K} {t : K}

def cut (S : Finset A) (v : σ) : K := if b v ∈ S then 1 else 0

omit [IsUltrametricDist K] in
theorem cut_bounded (S : Finset A) : Bounded (cut (K := K) b S) := by
  intro v; unfold cut; split <;> simp

omit [IsUltrametricDist K] in
theorem cut_insert {i : A} {S : Finset A} (hi : i ∉ S) :
    cut (K := K) b (insert i S) = axis b i 1 + cut b S := by
  ext v
  by_cases h : b v = i
  · simp [cut,axis,h,hi]
  · simp [cut,axis,h]

omit [IsUltrametricDist K] in
@[simp] theorem cut_empty : cut (K := K) b ∅ = 0 := by ext v; simp [cut]

omit [IsUltrametricDist K] in
@[simp] theorem cut_univ [Fintype A] : cut (K := K) b univ = 1 := by ext v; simp [cut]

theorem Cube.pair_union (hF : F.constantCoeff = 1) (h : Cube F) (hu : Bounded u)
    (hp : ∀ i j : A, i ≠ j → Integral (rescale u (biform F (axis b i 1) (axis b j 1))))
    (j : A) (S : Finset A) (hj : j ∉ S) :
    Integral (rescale u (biform F (cut b S) (axis b j 1))) := by
  induction S using Finset.induction_on with
  | empty => rw [cut_empty, biform_zero _ hF, map_one]; exact .one
  | @insert i S hi ih =>
    rw [mem_insert, not_or] at hj
    rw [cut_insert b hi]
    apply ((h _ _ _ (axis_bounded b i (by simp)) (cut_bounded b S)
      (axis_bounded b j (by simp))).shrink hu).integral
    rw [map_mul]
    exact (hp i j (Ne.symm hj.1)).mul (ih hj.2)

theorem Cube.union (hF : F.constantCoeff = 1) (h : Cube F) (hu : Bounded u)
    (hs : ∀ i : A, Integral (rescale (axis b i 1) F))
    (hp : ∀ i j : A, i ≠ j → Integral (rescale u (biform F (axis b i 1) (axis b j 1))))
    (S : Finset A) : Integral (rescale u (rescale (cut b S) F)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [cut_empty, rescale_zero_apply, hF, map_one, map_one]
    exact .one
  | @insert i S hi ih =>
    rw [cut_insert b hi, add_comm, ← biform_mul _ _ hF, map_mul, map_mul]
    exact (h.pair_union b hF hu hp i S hi).mul (ih.mul ((hs i).shrink hu))

/-- Rigidified similitude for a scalar that acts by a unit on block i
and has a multiplier in the maximal ideal. -/
def Similitude (i : A) (F : MvPowerSeries σ K) : Prop :=
  ∃ (a : K) (n : ℕ), ‖a‖ = 1 ∧ ‖(n : K)‖ < 1 ∧
    Equivalent (rescale (axis b i a) F) (rescale (axis b i 1) F ^ n)

theorem Similitude.integral [DecidableEq σ] (hF : F.constantCoeff = 1)
    (i : A) (h : Similitude b i F) : Integral (rescale (axis b i 1) F) := by
  obtain ⟨a,n,ha,hn,he⟩ := h
  apply single_integral (by simp [hF]) (v := fun _ => a) (fun _ => ha) hn
  have he' : axis b i (1 : K) * (fun _ => a) = axis b i a := by
    ext v; by_cases hv : b v = i <;> simp [axis,hv]
  rw [rescale_rescale, he']
  exact he

/-- The arithmetic comparisons required of the normalized frame
in the original Cartesian product of Lie discs. -/
structure Frame (τ : A) (F : MvPowerSeries σ K) (t : K) : Prop where
  origin : F.constantCoeff = 1
  cube : Cube F
  sim : ∀ i, Similitude b i F
  adj : ∀ i j, i ≠ τ → i ≠ j → Adjunction b i j F t

variable {b} {τ : A}

/-- The normalized frame is integral if only the blocks away from τ
are decreased by the common factor t. -/
theorem Frame.integral [Fintype A] [DecidableEq σ] (h : Frame b τ F t)
    (p : ℕ) (hp : 0 < p) (hp₀ : 0 < ‖(p : K)‖) (hp₁ : ‖(p : K)‖ < 1)
    (htp : ‖t‖ ≤ ‖(p : K)‖) (hu : Bounded u) (hoff : ∀ v, b v ≠ τ → ‖u v‖ ≤ ‖t‖) :
    Integral (rescale u F) := by
  have hpairs : ∀ i j, i ≠ τ → i ≠ j →
      Integral (rescale u (biform F (axis b i 1) (axis b j 1))) := by
    intro i j hi hij
    exact h.cube.pair b i j h.origin hij p hp hp₀ hp₁ htp (h.adj i j hi hij) hu
      (fun v hv => hoff v (hv ▸ hi))
  have hh := h.cube.union b h.origin hu (fun i => (h.sim i).integral b h.origin i)
    (fun i j hij => by
      by_cases hi : i = τ
      · subst i; rw [biform_comm]; exact hpairs _ _ hij.symm hij.symm
      · exact hpairs i j hi hij) univ
  simpa using hh

end Colmez.Local.Fixed
